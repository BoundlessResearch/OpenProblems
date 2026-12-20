/* Boundless Research — bound ledger: gap status, badges, the Bounds panel, home "Gaps to close" and bound activity.
   Data contract (spec-bounds): index rows may carry `g` (gap status) and `nb` {u, l}; p/<id>.json may carry `ledger`
   (array of entries, or {upper, lower, records}) and `formal.records`. When absent, a provisional ledger is derived
   client-side from `bounds`, featured `upper`/`lower` text, formal targets and accepted proofs. */
(function () {
  "use strict";
  const BR = window.BR;
  const { h, t } = BR;

  BR.GAPS = ["gap", "missing-lower", "missing-upper", "tight", "unrecorded"];
  const GAP_SET = new Set(BR.GAPS);
  BR.gapOfRow = (p) => (p && typeof p.g === "string" && GAP_SET.has(p.g) ? p.g : null);
  BR.hasGapData = (rows) => (rows || []).some((r) => BR.gapOfRow(r));

  /* evidence tags from the catalogue: V, V-abs, V-num, P, P-sketch, P-cond, C, N … (brackets and spacing vary) */
  function normTag(raw) {
    return String(raw || "").replace(/[\[\]]/g, "").replace(/\s+/g, "").replace(/^Vabs$/i, "V-abs").replace(/^Vnum$/i, "V-num").trim();
  }
  const KNOWN_TAGS = { V: 1, "V-abs": 1, "V-num": 1 };
  function tagClass(tag) {
    if (/^V/.test(tag)) return "ev-v";
    if (/^P/.test(tag)) return "ev-p";
    if (/^C/.test(tag)) return "ev-c";
    return "ev-n";
  }
  function verdictClass(v) {
    const s = String(v || "").toLowerCase();
    if (!s) return "";
    if (/^verified|proved/.test(s)) return "vd-ok";
    if (/refuted|withdrawn|doubtful/.test(s)) return "vd-bad";
    if (/conditional|conjecture|not established|unproved/.test(s)) return "vd-cond";
    return "vd-plain";
  }
  const isVerified = (e) => /^verified|proved/i.test(String(e.verdict || "")) || /^V/.test(normTag(e.evidence));

  function normEntry(e, side) {
    return {
      side: e.side || side,
      expr: e.expr != null ? e.expr : (e.text != null ? e.text : (e.rate || "")),
      regime: e.regime || "", model: e.model || "",
      evidence: e.evidence || "", verdict: e.verdict || "",
      origin: e.origin === "here" || e.origin === "literature" ? e.origin : "",
      formal: e.formal && e.formal.ref ? e.formal : null,
      tight: !!e.tight,
    };
  }

  /* -> {upper:[], lower:[], tight:[], records:[], targets:{}, accepted:{}, g, nb:{u,l}, provisional} */
  BR.ledgerOf = function (d, row) {
    const out = { upper: [], lower: [], tight: [], records: [], results: [], targets: {}, accepted: {}, provisional: false };
    const formal = d.formal || {};
    const targets = d.targets || formal.targets || {};
    for (const k of ["whole", "upper", "lower"]) if (targets[k]) out.targets[k] = targets[k];
    for (const pr of d.proofs || []) if (pr && pr.track) out.accepted[pr.track] = pr;

    const led = d.ledger;
    let entries = null;
    if (Array.isArray(led)) entries = led.map((e) => normEntry(e));
    else if (led && typeof led === "object") {
      entries = [].concat(
        (led.upper || []).map((e) => normEntry(e, "upper")),
        (led.lower || []).map((e) => normEntry(e, "lower")),
        (led.entries || []).map((e) => normEntry(e)),
      );
      if (Array.isArray(led.records)) out.records = led.records.slice();
      if (Array.isArray(led.results)) out.results = led.results.filter((r) => !r.side);
    }
    if (!entries) {
      out.provisional = true;
      entries = [];
      for (const b of d.bounds || []) {
        if (!b) continue;
        if (b.kind === "both") entries.push(normEntry(Object.assign({}, b, { side: "upper", tight: true })), normEntry(Object.assign({}, b, { side: "lower", tight: true })));
        else if (b.kind === "upper" || b.kind === "lower") entries.push(normEntry(b, b.kind));
      }
      if (d.upper) entries.push(normEntry({ text: d.upper }, "upper"));
      if (d.lower) entries.push(normEntry({ text: d.lower }, "lower"));
    }
    if (!out.records.length) {
      const recs = formal.records || d.records;
      if (Array.isArray(recs)) out.records = recs.slice();
    }
    out.records = out.records.filter((r) => r && (r.side === "upper" || r.side === "lower"));

    const seenTight = new Set();
    for (const e of entries) {
      if (!e.expr && !e.formal) continue;
      if (e.tight) {
        const key = e.expr + "|" + e.regime + "|" + e.model;
        if (!seenTight.has(key)) { seenTight.add(key); out.tight.push(e); }
      } else if (e.side === "upper") out.upper.push(e);
      else if (e.side === "lower") out.lower.push(e);
    }
    for (const side of ["upper", "lower"]) {
      const bests = new Set(out.records.filter((r) => r.side === side && r.best != null).map((r) => String(r.best).trim()));
      out[side] = out[side].filter((e) => !bests.has(String(e.expr).replace(/\$/g, "").trim()));
      for (const e of out[side]) if (e.formal && e.formal.ref === out.targets[side]) e.formal = null;
    }
    const nu = out.upper.length + out.tight.length + out.records.filter((r) => r.side === "upper").length;
    const nl = out.lower.length + out.tight.length + out.records.filter((r) => r.side === "lower").length;
    out.nb = { u: nu, l: nl };
    /* numeric width of the gap when both sides carry a plain number (records or numeric entries) */
    const num = (x) => {
      const m = String(x == null ? "" : x).replace(/\$/g, "").trim().match(/^(-?\d+(?:\.\d+)?)(?:\s*\/\s*(\d+))?$/);
      return m ? Number(m[1]) / (m[2] ? Number(m[2]) : 1) : null;
    };
    const sideNum = (side) => {
      const r = out.records.find((x) => x.side === side && num(x.best) != null);
      if (r) return num(r.best);
      const vals = out[side].map((e) => num(e.expr)).filter((v) => v != null);
      if (!vals.length) return null;
      return side === "upper" ? Math.min(...vals) : Math.max(...vals);
    };
    const U = sideNum("upper"), Lo = sideNum("lower");
    out.width = U != null && Lo != null && U >= Lo ? Math.round((U - Lo) * 1e6) / 1e6 : null;

    let g = (row && BR.gapOfRow(row)) || (GAP_SET.has(d.g) ? d.g : null) || (GAP_SET.has(d.gap) ? d.gap : null);
    if (!g) {
      if (out.tight.some(isVerified) || out.accepted.whole) g = "tight";
      else if (nu && nl) g = "gap";
      else if (nu) g = "missing-lower";
      else if (nl) g = "missing-upper";
      else g = "unrecorded";
    }
    out.g = g;
    return out;
  };

  /* glyph: the bounds as two parallel upward staircases (upper over lower), encoding the record */
  const UP = 'M1 6.5H6.5V4.5H12V2.5H17', LO = 'M1 12.5H6.5V10.5H12V8.5H17';
  const GLYPH = {
    gap: '<path d="' + UP + '" stroke="var(--upper)"/><path d="' + LO + '" stroke="var(--lower)"/>',
    tight: '<path d="M1 8.2H6.5V6.2H12V4.2H16" stroke="var(--upper)"/><path d="M1 10H6.5V8H12V6H16" stroke="var(--lower)"/><circle cx="16.5" cy="4.2" r="1.4" fill="var(--st-solved)" stroke="none"/>',
    "missing-lower": '<path d="' + UP + '" stroke="var(--upper)"/><path d="' + LO + '" stroke="var(--faint)" stroke-dasharray="2 2.2"/>',
    "missing-upper": '<path d="' + UP + '" stroke="var(--faint)" stroke-dasharray="2 2.2"/><path d="' + LO + '" stroke="var(--lower)"/>',
    unrecorded: '<path d="' + UP + '" stroke="var(--faint)" stroke-dasharray="2 2.2"/><path d="' + LO + '" stroke="var(--faint)" stroke-dasharray="2 2.2"/>',
  };
  BR.gapGlyph = function (g) {
    return h("span", { class: "gap-glyph", "aria-hidden": "true", html: '<svg viewBox="0 0 18 14" width="18" height="14" fill="none" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round">' + (GLYPH[g] || GLYPH.unrecorded) + "</svg>" });
  };
  BR.gapBadge = function (g, opts) {
    if (!g) return null;
    opts = opts || {};
    return h("span", { class: "gap-badge g-" + g + (opts.quiet ? " quiet" : ""), "data-tip": t("gap.tip"), "aria-label": t("gap." + g) + " — " + t("gap.tip") }, [BR.gapGlyph(g), h("span", { text: t("gap." + g) })]);
  };

  /* ------------------------------------------------------------ Bounds panel (problem page) */
  function evidencePill(raw) {
    const tag = normTag(raw);
    if (!tag) return null;
    const parts = tag.split(/[,+]/).filter(Boolean);
    return h("span", { class: "ev-tags" }, parts.map((p) => h("span", {
      class: "ev-tag " + tagClass(p),
      "data-tip": KNOWN_TAGS[p] ? t("evidence." + p) : t("evidence.other", { tag: p }),
      text: p,
    })));
  }
  function originNode(o) {
    if (!o) return null;
    return h("span", { class: "origin o-" + o, "data-tip": o === "here" ? t("honesty") : null, text: t(o === "here" ? "bounds.originHere" : "bounds.originLit") });
  }
  function leanRef(id, f) {
    if (!f || !f.ref) return null;
    return h("a", { class: "lean-ref", href: "#/p/" + id + ":lean", "data-tip": t("bounds.formal." + (f.kind || "target")) }, [
      h("span", { class: "lr-k", text: "Lean" }), h("code", { class: "no-math", text: String(f.ref).split(".").slice(-1)[0] }),
    ]);
  }
  function entryNode(id, e) {
    const meta = [e.regime, e.model].filter((x) => x && x !== "—");
    const solo = !meta.length && !e.evidence && !e.verdict && !e.origin && !e.formal;
    return h("li", { class: "bentry" + (solo ? " solo" : "") }, [
      h("div", { class: "bexpr" }, BR.math(e.expr || "—", "prose")),
      solo ? null : h("div", { class: "bmeta" }, [
        meta.length ? h("span", { class: "bctx" }, meta.map((m, i) => [i ? h("span", { class: "sep", text: "·" }) : null, BR.math(m, "", "span")])) : null,
        h("span", { class: "btags" }, [
          evidencePill(e.evidence),
          e.verdict ? h("span", { class: "verdict " + verdictClass(e.verdict), text: e.verdict }) : null,
          originNode(e.origin),
          leanRef(id, e.formal),
        ]),
      ]),
    ]);
  }
  function recordNode(id, r) {
    const hist = Array.isArray(r.history) ? r.history.slice().reverse() : [];
    return h("div", { class: "brecord" }, [
      h("div", { class: "br-main" }, [
        h("span", { class: "overline", text: t("bounds.currentBest") }),
        h("span", { class: "br-val num", text: r.best != null ? String(r.best) : "—" }),
        h("span", { class: "br-src" }, [
          r.family ? h("code", { class: "no-math", text: String(r.family).split(".").slice(-1)[0] }) : null,
          r.source ? h("span", { class: "dim", text: r.source }) : null,
        ]),
      ]),
      hist.length ? h("ol", { class: "br-hist" }, hist.slice(0, 6).map((x) => h("li", null, [
        h("span", { class: "num", text: x.param != null ? String(x.param) : (x.value != null ? String(x.value) : "—") }),
        x.handle ? h("a", { class: "handle", href: "#/a/" + encodeURIComponent(x.handle), text: x.handle }) : h("span", { class: "dim", text: x.source || "" }),
        h("span", { class: "when", text: x.date ? BR.fmtDate(x.date) : "" }),
      ]))) : null,
    ]);
  }
  function laneNode(id, side, L, onImprove) {
    const entries = L[side];
    const recs = L.records.filter((r) => r.side === side);
    const target = L.targets[side];
    const accepted = L.accepted[side];
    const n = entries.length + recs.length;
    const body = [];
    for (const r of recs) body.push(recordNode(id, r));
    if (entries.length) body.push(h("ul", { class: "bentries" }, entries.map((e) => entryNode(id, e))));
    if (target) {
      body.push(h("div", { class: "btarget" }, [
        h("span", { class: "overline", text: t("bounds.leanTarget") }),
        h("code", { class: "no-math", text: target }),
        accepted ? h("span", { class: "ok" }, [BR.icon("check"), t("p.accepted")]) : null,
      ]));
    }
    if (!body.length) body.push(h("p", { class: "bnone", text: t(L.tight.length ? "bounds.seeTight" : "bounds.none." + side) }));
    const canImprove = (target && !accepted) || recs.length;
    return h("div", { class: "blane lane-" + side }, [
      h("div", { class: "blane-head" }, [
        h("span", { class: "bl-mark", "aria-hidden": "true" }),
        h("span", { class: "bl-name", text: t("p." + side) }),
        n ? h("span", { class: "key", text: BR.fmt(n) }) : null,
        h("span", { class: "spacer" }),
        canImprove ? h("button", { class: "improve", type: "button", onclick: onImprove, text: t("bounds.improve") }) : null,
      ]),
      h("div", { class: "blane-body" }, body),
    ]);
  }
  BR.boundsPanel = function (id, L, onImprove) {
    const g = L.g;
    const mid = h("div", { class: "bgap g-" + g }, [
      h("span", { class: "bg-rail", "aria-hidden": "true" }),
      h("span", { class: "bg-delta", "aria-hidden": "true", text: g === "tight" ? "Δ = 0" : (L.width != null && g === "gap" ? "Δ = " + BR.fmt(L.width) : "Δ") }),
      h("span", { class: "bg-label", text: t("gap.long." + g) }),
      L.tight.length ? h("div", { class: "bg-tight" }, [
        h("span", { class: "overline", text: t("bounds.matching") }),
        h("ul", { class: "bentries" }, L.tight.map((e) => entryNode(id, e))),
      ]) : null,
      L.targets.whole ? h("div", { class: "btarget" }, [
        h("span", { class: "overline", text: t("bounds.wholeTarget") }),
        h("code", { class: "no-math", text: L.targets.whole }),
        L.accepted.whole ? h("span", { class: "ok" }, [BR.icon("check"), t("p.accepted")]) : null,
      ]) : null,
    ]);
    return h("div", { class: "bpanel panel g-" + g }, [
      laneNode(id, "upper", L, onImprove),
      mid,
      laneNode(id, "lower", L, onImprove),
      h("p", { class: "bfoot" }, [
        BR.icon("info"), h("span", { text: t("gap.tip") }),
        L.results.length ? h("span", { class: "bf-extra" }, [t("bounds.sideless", { n: BR.fmt(L.results.length) }), " ", h("a", { href: "#/p/" + id + ":lean", text: t("bounds.toLean") })]) : null,
      ]),
    ]);
  };

  /* ------------------------------------------------------------ home: gaps to close */
  const score = (p) => (BR.difficultyOf(p) || 2.5) * (BR.valueOf(p) || 2.5);
  /* rows with status gap; when the index has no `g`, derive it from a small set of detail records */
  BR.gapsToClose = async function (index, limit) {
    limit = limit || 6;
    const open = index.filter((p) => p.status === "open" || p.status === "partial");
    if (BR.hasGapData(index)) {
      return open.filter((p) => BR.gapOfRow(p) === "gap").sort((a, b) => score(b) - score(a)).slice(0, limit).map((p) => ({ p, nb: p.nb || null }));
    }
    const cands = open.filter((p) => p.lean !== "unstated" || p.readme).sort((a, b) => score(b) - score(a)).slice(0, 16);
    const details = await Promise.all(cands.map((p) => BR.problem(p.id).catch(() => null)));
    const out = [];
    details.forEach((d, i) => {
      if (!d) return;
      const L = BR.ledgerOf(d, cands[i]);
      if (L.g === "gap") out.push({ p: cands[i], nb: L.nb });
    });
    return out.slice(0, limit);
  };
  /* the bound ladder: the upper and lower bounds as two parallel dashed lines with one step up (a
     record improving), the band between them shaded and the gap still open at the right (as in the site's mark) */
  let funnelId = 0;
  BR.funnelSvg = function () {
    const id = "fg" + (++funnelId);
    const up = "M0 22H92V15H184", lo = "M0 36H92V29H184";
    return '<svg viewBox="0 0 200 44" preserveAspectRatio="none">' +
      '<defs><linearGradient id="' + id + '" x1="0" y1="0" x2="0" y2="1">' +
      '<stop offset="0" style="stop-color:var(--upper)"/><stop offset="1" style="stop-color:var(--lower)"/></linearGradient></defs>' +
      '<path class="band" d="' + up + 'L184 29L92 29L92 36L0 36Z" fill="url(#' + id + ')"/>' +
      '<path class="u" d="' + up + '"/><path class="l" d="' + lo + '"/></svg>' +
      // end points as HTML dots: the svg stretches with the card, a circle inside it would not stay round
      '<i class="dot u"></i><i class="dot l"></i>';
  };
  BR.gapCard = function (item, fields) {
    const p = item.p;
    const nb = item.nb;
    return h("a", { class: "panel gcard hoverable", href: "#/p/" + p.id }, [
      h("div", { class: "gcard-top" }, [h("span", { class: "overline", text: BR.fieldName(fields, p.field) }), BR.stars(BR.difficultyOf(p), BR.difficultySource(p))]),
      h("span", { class: "gcard-title", text: BR.titleOf(p) }),
      h("div", { class: "gcard-funnel", "aria-hidden": "true", html: BR.funnelSvg() }),
      h("div", { class: "gcard-foot" }, [
        nb ? h("span", { class: "key" }, [h("span", { class: "c-u", text: t("bounds.nUpper", { n: BR.fmt(nb.u || 0) }) }), " · ", h("span", { class: "c-l", text: t("bounds.nLower", { n: BR.fmt(nb.l || 0) }) })]) : null,
        h("span", { class: "spacer" }),
        BR.statusPill(p.status),
      ]),
    ]);
  };

  /* ------------------------------------------------------------ bound activity */
  /* desk events: upper_bound_improved / lower_bound_improved / gap_closed (detail: side, param, previousBest);
     a record merge or a whole-target proof also logs its own explicit event, so those merges are skipped. */
  const BOUND_TYPES = { upper_bound_improved: "upper", lower_bound_improved: "lower", gap_closed: "closed", upper_improved: "upper", lower_improved: "lower" };
  BR.boundEventKind = function (ev) {
    const d = ev.detail || {};
    if (BOUND_TYPES[ev.type]) return BOUND_TYPES[ev.type];
    if (ev.type === "merge" && (d.kind === "proof" || !d.kind)) {
      if (d.track === "upper") return "upper";
      if (d.track === "lower") return "lower";
    }
    return null;
  };
  BR.boundActivity = function (events, lookup, limit) {
    const rows = (events || []).map((ev) => [ev, BR.boundEventKind(ev)]).filter(([, k]) => k).slice(0, limit || 6);
    if (!rows.length) return null;
    return h("ul", { class: "bticker" }, rows.map(([ev, k]) => {
      const p = lookup[ev.problem];
      const d = ev.detail || {};
      return h("li", { class: "bt-" + k }, [
        h("span", { class: "bt-mark", "aria-hidden": "true" }),
        h("div", { class: "bt-main" }, [
          h("span", { class: "bt-kind", text: t("bact." + k) }),
          h("a", { class: "bt-title", href: "#/p/" + ev.problem, text: p ? BR.titleOf(p) : ev.problem }),
          h("span", { class: "bt-meta" }, [
            ev.handle ? h("span", { class: "handle", text: ev.handle }) : null,
            d.param != null ? h("span", { class: "num", text: (d.previousBest != null ? d.previousBest + " → " : "") + d.param }) : null,
            h("span", { class: "when", text: BR.timeAgo(ev.created) }),
          ]),
        ]),
      ]);
    }));
  };
})();
