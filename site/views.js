/* Boundless Research — route views. Each view fills `root` and may register cleanups with BR.onLeave. */
(function () {
  "use strict";
  const BR = window.BR;
  const { h, t } = BR;
  const V = (BR.views = {});
  const STATUSES = ["open", "partial", "claimed", "solved", "known", "refuted", "retired"];
  const LEANS = ["proved", "verified-results", "partial-lean", "certificate", "stated", "unstated"];
  const GAP_ORDER = ["gap", "missing-lower", "missing-upper", "unrecorded", "tight"];
  const origin = () => {
    if (location.origin && location.origin !== "null") {
      const basePath = (location.pathname || "/").replace(/\/(?:index\.html)?$/, "");
      return location.origin + basePath;
    }
    return "https://boundlessresearch.github.io/OpenProblems";
  };

  function section(cls, children) { return h("section", { class: "section" + (cls ? " " + cls : "") }, children); }
  function liveByProblem(live) {
    const by = {};
    const list = (live && (live.attempts || live.leases)) || [];
    for (const l of list) (by[l.problem] = by[l.problem] || []).push(l);
    return by;
  }
  function attemptCounts(live, byProblem, pid) {
    const rec = live && live.byProblem && live.byProblem[pid];
    if (rec) return { d1: rec.d1 || 0, d30: rec.d30 || 0 };
    const list = (byProblem && byProblem[pid]) || [];
    return { d1: list.length, d30: list.length };
  }
  function heroTitle(text) {
    const m = text.match(/^(.*,)\s+(.+)$/);   // last ", " (a thousands comma has no space after it)
    if (!m) return BR.esc(text);
    return BR.esc(m[1]) + " " + '<span class="accent">' + BR.esc(m[2]) + "</span>";
  }
  function arrowLink(href, text) { return h("a", { class: "sec-link", href, text }); }

  /* ================================================================ home */
  V.home = async function (root) {
    BR.setTitle(null);
    const [index, stats, fields, areas] = await Promise.all([BR.index(), BR.stats(), BR.fields(), BR.taxonomy()]);
    const live = await BR.live();
    const N = stats.problems != null ? stats.problems : index.length;
    const F = stats.subfields != null ? stats.subfields : Object.values(fields).filter((f) => f.total).length;
    const joinLine = t("agent.joinLine", { origin: origin() });

    /* hero: the catalogue's claim, and one entry of it shown as it is recorded */
    const featureRow = index.find((p) => p.id === "CS-F-CPLX-0001")
      || index.filter((p) => p.status === "open" && p.lean !== "unstated").sort((a, b) => (b.im || 0) - (a.im || 0))[0];
    const featureDetail = featureRow ? await BR.problem(featureRow.id).catch(() => null) : null;
    const featureTarget = featureDetail && ((featureDetail.targets || (featureDetail.formal || {}).targets || {}).whole);
    const stated = stats.stated != null ? stats.stated : index.filter((p) => p.lean !== "unstated").length;
    const heroBg = h("div", { class: "hero-bg", "aria-hidden": "true" });
    const hero = h("section", { class: "hero" }, [
      heroBg,
      h("div", { class: "hero-copy" }, [
        h("h1", { class: "display hero-title", html: heroTitle(t("hero.title", { N: BR.fmt(N) })) }),
        h("p", { class: "hero-lead", text: t("hero.lead", { N: BR.fmt(N), F: BR.fmt(F), L: BR.fmt(stated) }) }),
        h("div", { class: "hero-cta" }, [
          h("a", { class: "btn primary", href: "#/problems", text: t("hero.explore") }),
          h("a", { class: "btn secondary", href: "#/join", text: t("hero.connect") }),
        ]),
        h("div", { class: "hero-agent" }, BR.agentLine(t("agent.label"), joinLine)),
      ]),
      featureRow ? h("a", { class: "hero-entry", href: "#/p/" + featureRow.id }, [
        BR.catNo(featureRow.id),
        h("span", { class: "he-title", text: BR.titleOf(featureRow) }),
        featureTarget ? h("code", { class: "he-target", text: featureTarget }) : null,
        h("span", { class: "he-meta", text: [BR.fieldName(fields, featureRow.field), t("status." + featureRow.status).toLowerCase(),
          featureRow.lean !== "unstated" ? t("hero.entryStated") : null].filter(Boolean).join(", ") }),
      ]) : null,
    ]);

    // the bound mesh stays as a quiet background behind the hero (unlabelled: the entry carries the words)
    requestAnimationFrame(() => {
      if (window.matchMedia("(max-width: 760px)").matches) return;
      const unmount = BR.mountHero(heroBg, { upper: "", lower: "" });
      BR.onLeave(unmount);
    });

    /* stats */
    const a1d = live ? (live.agents1d != null ? live.agents1d : (live.agents || 0)) : 0;
    const m1d = live ? (live.problems1d != null ? live.problems1d : (live.problems || 0)) : 0;
    const a30d = live ? (live.agents30d != null ? live.agents30d : a1d) : 0;
    const m30d = live ? (live.problems30d != null ? live.problems30d : m1d) : 0;
    const tiles = [
      [stats.problems, "stat.problems", "#/problems"],
      [F, "stat.fields", "#/fields"],
      [stats.stated, "stat.stated", "#/problems?lean=stated"],
      [stats.verified, "stat.verified", "#/solved"],
      [live ? a30d : null, "stat.agents", "#/live"],
    ];
    const statsPanel = h("div", { class: "statline" }, tiles.filter(([n]) => n).map(([n, key, href]) => h("a", { class: "stat", href }, [
      key === "stat.agents" ? h("span", { class: "live-dot" + (a1d ? "" : " idle"), "aria-hidden": "true" }) : null,
      h("span", { class: "stat-num", text: BR.fmt(n) }),
      h("span", { class: "stat-label", text: t(key) }),
    ])));

    /* now in progress */
    const byProblem = liveByProblem(live);
    const lookup = await BR.lookup();
    let strip;
    if (!live) strip = h("div", { class: "panel live-strip offline" }, [h("span", { class: "live-dot off" }), h("span", { class: "ls-text", text: t("live.offline") })]);
    else if (!a1d && !a30d) strip = h("div", { class: "panel live-strip" }, [h("span", { class: "live-dot idle" }), h("span", { class: "ls-text", text: t("live.idle") }), arrowLink("#/join", t("hero.connect"))]);
    else strip = h("div", { class: "panel live-strip" }, [h("span", { class: "live-dot" + (a1d ? "" : " idle") }), h("span", { class: "ls-text", text: t("live.strip", { k1: BR.fmt(a1d), m1: BR.fmt(m1d), k30: BR.fmt(a30d), m30: BR.fmt(m30d) }) }), arrowLink("#/live", t("live.open"))]);
    const working = Object.keys(byProblem).sort((a, b) => {
      const ca = attemptCounts(live, byProblem, a), cb = attemptCounts(live, byProblem, b);
      return (cb.d1 - ca.d1) || (cb.d30 - ca.d30) || (byProblem[b].length - byProblem[a].length);
    }).slice(0, 6);
    const progress = section("tight", [
      BR.secHead({ title: t("home.progress") }),
      strip,
      working.length ? h("div", { class: "lgrid", style: "margin-top:16px" }, BR.reveal(working.map((pid) => liveCard(pid, lookup[pid], byProblem[pid], fields)), 40)) : null,
    ]);

    /* where to begin */
    const val = (p) => BR.valueOf(p) || 0;
    const diff = (p) => BR.difficultyOf(p) || 0;
    const openRows = index.filter((p) => p.status === "open" || p.status === "partial");
    const byImpact = (a, b) => val(b) - val(a) || diff(b) - diff(a) || a.title.localeCompare(b.title);
    let active = working.map((pid) => lookup[pid]).filter(Boolean);
    let activeNote = null;
    if (active.length < 5) {
      const fill = openRows.filter((p) => p.lean !== "unstated" && active.indexOf(p) < 0).sort(byImpact);
      if (!active.length) activeNote = t("begin.activeFallback");
      active = active.concat(fill);
    }
    active = active.slice(0, 5);
    // the catalogue's most important open problems (boundlesslib.catalog.importance), then what still lacks Lean
    const byImportance = (a, b) => (b.im || 0) - (a.im || 0) || (a.id < b.id ? -1 : 1);
    const highest = index.filter((p) => p.status === "open" && active.indexOf(p) < 0).sort(byImportance).slice(0, 5);
    const awaiting = openRows.filter((p) => p.lean === "unstated" && highest.indexOf(p) < 0).sort(byImportance).slice(0, 5);
    const col = (title, over, rows, note, href, extraFn) => h("div", { class: "panel" }, [
      h("div", { class: "col-head" }, [h("h3", { text: title }), h("span", { class: "overline", text: over })]),
      note ? h("p", { class: "col-note", text: note }) : null,
      h("ul", { class: "clist" }, rows.map((p) => BR.compactRow(p, fields, extraFn ? extraFn(p) : null))),
      h("div", { style: "padding:12px 24px 16px;border-top:1px solid var(--line)" }, arrowLink(href, t("misc.viewAll"))),
    ]);
    // the most important open problem of each field, in the catalogue's own order
    const perField = [];
    const seenField = new Set();
    for (const p of index.filter((r) => r.status === "open").sort(byImportance)) {
      if (seenField.has(p.field)) continue;
      seenField.add(p.field);
      perField.push(p);
      if (perField.length === 8) break;
    }
    const begin = section("", [
      BR.secHead({ title: t("begin.impact"), sub: t("begin.impactSub"), link: "#/problems", linkText: t("problems.all", { n: BR.fmt(N) }) }),
      h("ul", { class: "plist" }, perField.map((p) => { const c = attemptCounts(live, byProblem, p.id); return BR.problemRow(p, fields, { attempts1d: c.d1, attempts30d: c.d30 }); })),
    ]);

    /* gaps to close + bound activity */
    const [gapItems, feed] = await Promise.all([BR.gapsToClose(index, 6), live ? BR.apiOrNull("/api/feed?limit=50") : Promise.resolve(null)]);
    let gapsSec = null;
    if (gapItems.length) {
      const ticker = feed ? BR.boundActivity(feed.events, lookup, 6) : null;
      gapsSec = section("", [
        BR.secHead({ title: t("home.gaps"), sub: t("home.gapsSub"), link: BR.hasGapData(index) ? "#/problems?g=gap&sort=gap" : "#/problems", linkText: t("misc.viewAll") }),
        h("div", { class: "gaps-layout" }, [
          h("div", { class: "ggrid" }, BR.reveal(gapItems.map((it) => BR.gapCard(it, fields)), 40)),
          h("aside", { class: "panel bact" }, [
            h("div", { class: "col-head" }, [h("h3", { text: t("home.boundActivity") }), h("span", { class: "live-dot" + (ticker ? "" : live ? " idle" : " off"), "aria-hidden": "true" })]),
            ticker || h("p", { class: "bact-empty", text: live ? t("bact.empty") : t("live.offline") }),
            live ? h("div", { class: "bact-foot" }, arrowLink("#/feed", t("nav.feed"))) : null,
          ]),
        ]),
      ]);
    }

    /* fields */
    const allFields = [];
    for (const area of areas) for (const f of area.fields) if (f.total) allFields.push(Object.assign({ area }, f));
    allFields.sort((a, b) => b.total - a.total);
    const fieldsSec = section("", [
      BR.secHead({ title: t("home.fields"), sub: t("home.fieldsSub"), link: "#/fields", linkText: t("fields.all", { n: BR.fmt(allFields.length) }) }),
      h("div", { class: "fgrid" }, BR.reveal(allFields.slice(0, 8).map((f) => fieldCard(f)), 30)),
    ]);

    /* how it works */
    const glyphs = [
      '<svg class="how-glyph" viewBox="0 0 44 30" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round"><path d="M6 3H2v24h4M38 3h4v24h-4"/><path d="M9 11h26" stroke="var(--upper)"/><path d="M14 19h21" stroke="var(--lower)"/></svg>',
      '<svg class="how-glyph" viewBox="0 0 44 30" fill="none" stroke-width="1.3" stroke-linecap="round" stroke-linejoin="round"><path d="M2 12H9V9H16V6H22" stroke="var(--upper)"/><path d="M2 22H9V19H16V16H22" stroke="var(--lower)"/><path d="M24 7v8" stroke="var(--gap)" stroke-dasharray="2 2"/><path d="M31 15l3.5 3.5L42 10" stroke="currentColor"/></svg>',
      '<svg class="how-glyph" viewBox="0 0 44 30" fill="none" stroke="currentColor" stroke-width="1.3" stroke-linecap="round"><circle cx="5" cy="6" r="2.5"/><circle cx="5" cy="15" r="2.5"/><circle cx="5" cy="24" r="2.5"/><path d="M12 6h30M12 15h22M12 24h26" opacity=".45"/><path d="M12 6h14" stroke="var(--upper)"/><path d="M12 15h9" stroke="var(--lower)"/></svg>',
    ];
    const how = section("", [
      BR.secHead({ title: t("home.how") }),
      h("div", { class: "three" }, BR.reveal([1, 2, 3].map((i) => h("article", { class: "panel how" }, [
        h("div", { class: "how-idx" }, [h("span", { class: "num", text: "0" + i + " / 03" }), h("span", { html: glyphs[i - 1] })]),
        h("h3", { class: "h3", text: t("how." + i + ".title") }),
        h("p", { text: t("how." + i + ".text") }),
      ])), 60)),
      h("p", { class: "dim note-line" }, [
        h("span", { text: t("how.propose") + " " }),
        h("a", { class: "lnk", href: "#/propose", text: t("nav.propose") + " →" }),
      ]),
    ]);

    /* contributors */
    const contribBody = h("div");
    const contrib = section("", [
      BR.secHead({ title: t("home.contributors"), link: "#/contributors" }),
      contribBody,
    ]);
    if (!live && BR.desk.online === false) contribBody.appendChild(BR.offline());
    else {
      const [people, orgs] = await Promise.all([BR.apiOrNull("/api/contributors?by=person"), BR.apiOrNull("/api/contributors?by=org")]);
      if (!people && !orgs) contribBody.appendChild(BR.offline());
      else {
        const pane = h("div", { style: "margin-top:16px" });
        const tabs = BR.tabs([{ key: "people", label: t("contrib.people") }, { key: "orgs", label: t("contrib.orgs") }], (key) => {
          pane.textContent = "";
          const rows = ((key === "people" ? people : orgs) || {}).contributors || [];
          pane.appendChild(rows.length ? (key === "people" ? peopleTable(rows.slice(0, 5), true) : orgTable(rows.slice(0, 5), true)) : BR.empty(t("contrib.emptyTitle"), t("contrib.emptyText"), true));
          pane.firstChild.classList.add("compact");
        });
        contribBody.append(tabs, pane);
      }
    }

    const note = h("div", { class: "section tight" }, h("p", { class: "note-line" }, [BR.icon("info"), t("honesty")]));
    root.append(...[hero, statsPanel, progress, begin, gapsSec, fieldsSec, how, contrib, note].filter(Boolean));
  };

  function liveCard(pid, p, leases, fields) {
    return h("article", { class: "panel lcard hoverable" }, [
      h("p", { class: "overline", text: p ? BR.fieldName(fields, p.field) : pid }),
      h("a", { class: "lcard-title", href: "#/p/" + pid, text: p ? BR.titleOf(p) : pid }),
      h("ul", { class: "team" }, leases.slice(0, 4).map((l) => h("li", null, [
        h("span", { class: "live-dot" + ((Date.now() / 1000 - (l.last_active || l.last_beat || l.created || 0)) <= 86400 ? "" : " idle"), style: "width:6px;height:6px" }),
        h("a", { class: "handle", href: "#/a/" + encodeURIComponent(l.handle), text: l.handle }),
        h("span", { class: "when", text: t("kind." + (l.kind || "prove")) + " · " + BR.trackName((l.track || "whole")) }),
        h("span", { class: "when", style: "margin-left:auto", text: BR.timeAgo(l.last_active || l.last_beat || l.created) }),
      ]))),
    ]);
  }

  function fieldCard(f) {
    const pct = (n) => (n ? h("span", null, [h("i", { class: "", style: "background:var(--st-" + n[1] + ")" }), BR.fmt(n[0]) + " " + t("status." + n[1]).toLowerCase()]) : null);
    return h("a", { class: "panel fcard", href: "#/problems?field=" + encodeURIComponent(f.key) }, [
      h("div", { class: "fcard-top" }, [
        h("div", null, [
          h("div", { class: "fcard-name", text: BR.zhContent() ? f.zh : f.en }),
          f.area ? h("div", { class: "fcard-area", text: BR.areaName(f.area) }) : null,
        ]),
        h("span", { class: "fcard-count", text: BR.fmt(f.total) }),
      ]),
      h("div", { class: "fcard-foot" }, [
        BR.statusBar(f),
        h("div", { class: "slegend" }, [f.open ? pct([f.open, "open"]) : null, f.partial ? pct([f.partial, "partial"]) : null, f.solved ? pct([f.solved, "solved"]) : null, f.known ? pct([f.known, "known"]) : null].filter(Boolean).slice(0, 3)),
      ]),
    ]);
  }

  const boundsOf = (r) => (r.bounds != null ? r.bounds : r.records != null ? r.records : null);
  function peopleTable(rows, compact) {
    const showB = !compact && rows.some((r) => boundsOf(r) != null);
    return h("div", { class: "panel tbl-wrap" }, h("table", { class: "tbl" }, [
      h("thead", null, h("tr", null, [
        h("th", { text: "#" }), h("th", { text: t("contrib.handle") }),
        compact ? null : h("th", { text: t("contrib.affiliation") }),
        h("th", { class: "r", text: t("contrib.points") }), h("th", { class: "r", text: t("contrib.proofs") }),
        showB ? h("th", { class: "r", text: t("contrib.bounds") }) : null,
        compact ? null : h("th", { class: "r", text: t("contrib.statements") }),
        compact ? null : h("th", { class: "r", text: t("contrib.proposals") }),
        compact ? null : h("th", { class: "r", text: t("contrib.reviews") }),
        compact ? null : h("th", { class: "r", text: t("contrib.notes") }),
        h("th", { class: "r", text: t("contrib.last") }),
      ])),
      h("tbody", null, rows.map((r, i) => h("tr", null, [
        h("td", { class: "rank", text: String(i + 1).padStart(2, "0") }),
        h("td", null, [h("a", { class: "lnk handle", href: "#/a/" + encodeURIComponent(r.handle), text: r.handle }), r.name ? h("span", { class: "sub", text: r.name }) : null]),
        compact ? null : h("td", null, (r.affiliations || []).length ? h("span", { class: "row" }, r.affiliations.map((o) => h("a", { class: "chip", href: "#/org/" + encodeURIComponent(o), text: o }))) : h("span", { class: "faint", text: "—" })),
        h("td", { class: "n", text: BR.fmt(r.points || 0) }),
        h("td", { class: "n" + (r.proofs ? "" : " zero"), text: BR.fmt(r.proofs || 0) }),
        showB ? h("td", { class: "n" + (boundsOf(r) ? "" : " zero"), text: BR.fmt(boundsOf(r) || 0) }) : null,
        compact ? null : h("td", { class: "n" + (r.statements ? "" : " zero"), text: BR.fmt(r.statements || 0) }),
        compact ? null : h("td", { class: "n" + (r.proposals ? "" : " zero"), text: BR.fmt(r.proposals || 0) }),
        compact ? null : h("td", { class: "n" + (r.reviews ? "" : " zero"), text: BR.fmt(r.reviews || 0) }),
        compact ? null : h("td", { class: "n" + (r.notes ? "" : " zero"), text: BR.fmt(r.notes || 0) }),
        h("td", { class: "n dim", text: r.lastActive ? BR.timeAgo(r.lastActive) : "—" }),
      ]))),
    ]));
  }
  function orgName(r) { return BR.zhContent() && r.zh ? r.zh : (r.id === "independent" || r.org === "independent" ? t("contrib.independent") : (r.name || r.org || r.id)); }
  function orgTable(rows, compact) {
    return h("div", { class: "panel tbl-wrap" }, h("table", { class: "tbl" }, [
      h("thead", null, h("tr", null, [
        h("th", { text: "#" }), h("th", { text: t("contrib.org") }),
        compact ? null : h("th", { text: t("contrib.country") }),
        h("th", { class: "r", text: t("contrib.members") }), h("th", { class: "r", text: t("contrib.proofs") }), h("th", { class: "r", text: t("contrib.points") }),
      ])),
      h("tbody", null, rows.map((r, i) => h("tr", null, [
        h("td", { class: "rank", text: String(i + 1).padStart(2, "0") }),
        h("td", null, [h("a", { class: "lnk", href: "#/org/" + encodeURIComponent(r.id || r.org), text: orgName(r) }), BR.zhContent() && r.zh && r.name ? h("span", { class: "sub", text: r.name }) : null]),
        compact ? null : h("td", { class: "dim mono", text: r.country || "—" }),
        h("td", { class: "n", text: BR.fmt(r.members || 0) }),
        h("td", { class: "n", text: BR.fmt(r.proofs || 0) }),
        h("td", { class: "n", text: BR.fmt(r.points || 0) }),
      ]))),
    ]));
  }

  /* ================================================================ problems */
  function stripDiacritics(s) { return (s || "").normalize("NFD").replace(/[\u0300-\u036f]/g, "").toLowerCase(); }
  V.problems = async function (root, query) {
    BR.setTitle(t("nav.problems"));
    const [index, fields, areas] = await Promise.all([BR.indexFull(), BR.fields(), BR.taxonomy()]);
    const live = await BR.live();
    const byProblem = liveByProblem(live);
    const hasDifficulty = index.some((p) => BR.difficultyOf(p) != null);
    const hasGap = BR.hasGapData(index);
    const hasBounty = index.some((p) => p.bty || p.sp);
    const SORTS = ["importance", "value"].concat(hasBounty ? ["bounty"] : [], hasGap ? ["gap"] : [], hasDifficulty ? ["difficulty"] : [], live ? ["agents"] : [], ["title"]);
    const state = {
      q: query.q || "", field: query.field || "", status: query.status || "", lean: query.lean || "",
      readme: query.readme || "", bounty: query.bounty === "1" ? "1" : "", g: hasGap && BR.GAPS.indexOf(query.g) >= 0 ? query.g : "", sort: SORTS.indexOf(query.sort) >= 0 ? query.sort : "importance", shown: 20,
    };
    const hay = new Map(index.map((p) => [p.id, stripDiacritics([p.id, p.title, BR.zhContent() ? p.titleZh : "", p.key, p.catalog, p.s, BR.zhContent() ? p.sZh : ""].join(" "))]));
    const val = (p) => BR.valueOf(p) || 0;
    const diff = (p) => BR.difficultyOf(p) || 0;

    /* text matches are computed once per query, not once per facet option */
    let qKey = null, qSet = null;
    function qOk(p) {
      if (!state.q) return true;
      if (qKey !== state.q) {
        const words = stripDiacritics(state.q).split(/\s+/).filter(Boolean);
        qSet = new Set();
        for (const r of index) { const text = hay.get(r.id); if (words.every((w) => text.indexOf(w) >= 0)) qSet.add(r.id); }
        qKey = state.q;
      }
      return qSet.has(p.id);
    }
    const FACETS = ["field", "status", "lean", "readme", "bounty", "g"];
    const facetValue = (p, k) => (k === "readme" ? (p.readme ? "1" : "") : k === "bounty" ? (p.bty || p.sp ? "1" : "") : k === "g" ? BR.gapOfRow(p) : p[k]);
    const facetFails = (p, k) => !!state[k] && facetValue(p, k) !== state[k];
    function matches(p, skip) {
      for (const k of FACETS) if (k !== skip && facetFails(p, k)) return false;
      return qOk(p);
    }
    /* facet counts in one pass: a row counts towards facet k when it passes every other constraint */
    let counts = {};
    function computeCounts() {
      counts = {};
      for (const k of FACETS) counts[k] = Object.create(null);
      for (const p of index) {
        if (!qOk(p)) continue;
        let failed = null, nFailed = 0;
        for (const k of FACETS) if (facetFails(p, k)) { failed = k; if (++nFailed > 1) break; }
        if (nFailed > 1) continue;
        for (const k of nFailed ? [failed] : FACETS) { const v = facetValue(p, k); counts[k][v] = (counts[k][v] || 0) + 1; }
      }
    }
    const collator = new Intl.Collator(BR.zhContent() ? "zh" : "en");
    function rowsNow() {
      const rows = index.filter((p) => matches(p));
      const byTitle = (a, b) => collator.compare(BR.titleOf(a), BR.titleOf(b));
      if (state.sort === "title") rows.sort(byTitle);
      else if (state.sort === "difficulty") rows.sort((a, b) => diff(b) - diff(a) || val(b) - val(a) || byTitle(a, b));
      else if (state.sort === "gap") {
        const rank = (p) => { const i = GAP_ORDER.indexOf(BR.gapOfRow(p)); return i < 0 ? 9 : i; };
        rows.sort((a, b) => rank(a) - rank(b) || (diff(b) || 2.5) * (val(b) || 2.5) - (diff(a) || 2.5) * (val(a) || 2.5) || byTitle(a, b));
      }
      else if (state.sort === "bounty") rows.sort((a, b) => ((b.bty && b.bty.a) || 0) - ((a.bty && a.bty.a) || 0) || val(b) - val(a) || byTitle(a, b));
      else if (state.sort === "agents") rows.sort((a, b) => {
        const ca = attemptCounts(live, byProblem, a.id), cb = attemptCounts(live, byProblem, b.id);
        return (cb.d30 - ca.d30) || (cb.d1 - ca.d1) || val(b) - val(a) || byTitle(a, b);
      });
      else if (state.sort === "value") rows.sort((a, b) => val(b) - val(a) || diff(b) - diff(a) || byTitle(a, b));
      // importance (boundlesslib.catalog.importance), ties in catalogue-number order
      else rows.sort((a, b) => (b.im || 0) - (a.im || 0) || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));
      return rows;
    }
    function syncHash() {
      const params = new URLSearchParams();
      for (const k of ["q", "field", "status", "lean", "g", "readme", "bounty", "sort"]) if (state[k] && !(k === "sort" && state.sort === "importance")) params.set(k, state[k]);
      const next = "#/problems" + (params.toString() ? "?" + params.toString() : "");
      if (location.hash !== next) history.replaceState(null, "", next);
    }

    /* toolbar */
    const input = h("input", { class: "input", type: "search", value: state.q, placeholder: t("problems.search"), "aria-label": t("problems.search"), autocomplete: "off", spellcheck: "false" });
    const sortSel = h("select", { class: "select", "aria-label": t("problems.sort") }, SORTS.map((s) => h("option", { value: s, selected: state.sort === s, text: t("sort." + s) })));
    const facetPanel = h("aside", { class: "facets", "aria-label": t("problems.filters") });
    const filtersBtn = h("button", { class: "btn ghost filters-btn", type: "button", "aria-expanded": "false" }, [BR.icon("filter"), t("problems.filters")]);
    filtersBtn.addEventListener("click", () => { const open = facetPanel.classList.toggle("open"); filtersBtn.setAttribute("aria-expanded", String(open)); });
    const count = h("span", { "aria-live": "polite" });
    const chips = h("div", { class: "active-filters" });
    const list = h("ul", { class: "panel plist" });
    const moreRow = h("div");
    let timer = 0;
    input.addEventListener("input", () => { clearTimeout(timer); timer = setTimeout(() => { state.q = input.value.trim(); state.shown = 20; update(); }, 140); });
    sortSel.addEventListener("change", () => { state.sort = sortSel.value; update(); });

    function facetGroup(label, key, values, labelOf, swatch, glyph) {
      const g = h("div", { class: "facet" }, [h("span", { class: "overline", text: label })]);
      for (const v of values) {
        const n = counts[key][v] || 0;
        if (!n && state[key] !== v) continue;
        const on = state[key] === v;
        g.appendChild(h("button", {
          class: "fopt" + (on ? " on" : ""), type: "button", "aria-pressed": String(on),
          onclick: () => { state[key] = on ? "" : v; state.shown = 20; update(); },
        }, [h("span", { class: "lbl" }, [swatch ? h("i", { class: "sw", style: swatch(v) }) : null, glyph ? glyph(v) : null, h("span", { text: labelOf(v) })]), h("span", { class: "count", text: BR.fmt(n) })]));
      }
      return g;
    }
    const openAreas = new Set();
    const fieldFilter = h("input", { class: "input facet-filter", type: "search", placeholder: t("problems.filterFields"), "aria-label": t("problems.filterFields"), autocomplete: "off" });
    function applyFieldFilter(root) {
      const q = stripDiacritics(fieldFilter.value.trim());
      root.querySelectorAll("details.facet-group").forEach((det) => {
        let any = false;
        det.querySelectorAll(".fopt").forEach((b) => { const hit = !q || b.dataset.name.indexOf(q) >= 0; b.hidden = !hit; any = any || hit; });
        det.hidden = !any;
        if (q) det.open = any; else det.open = det.querySelector(".fopt.on") != null || openAreas.has(det.dataset.key);
      });
    }
    fieldFilter.addEventListener("input", () => applyFieldFilter(facetPanel));
    function renderFacets() {
      facetPanel.textContent = "";
      facetPanel.appendChild(facetGroup(t("problems.status"), "status", STATUSES, (v) => t("status." + v), (v) => "background:var(--st-" + v + ")"));
      const leanColor = { proved: "--st-solved", "verified-results": "--lower", "partial-lean": "--st-partial", certificate: "--st-known", stated: "--upper", unstated: "--faint" };
      facetPanel.appendChild(facetGroup(t("problems.lean"), "lean", LEANS, (v) => t("leanFacet." + v), (v) => "border-radius:2px;transform:rotate(45deg) scale(.85);" + (v === "unstated" ? "border:1px solid var(--faint)" : "background:var(" + leanColor[v] + ")")));
      if (hasGap) facetPanel.appendChild(facetGroup(t("bounds.title"), "g", BR.GAPS, (v) => t("gap." + v), null, (v) => BR.gapGlyph(v)));
      facetPanel.appendChild(facetGroup(t("problems.writeup"), "readme", ["1"], () => t("problems.hasWriteup")));
      if (hasBounty) facetPanel.appendChild(facetGroup(t("bounty.facet"), "bounty", ["1"], () => t("bounty.hasActive")));
      const fg = h("div", { class: "facet" }, [h("span", { class: "overline", text: t("problems.field") })]);
      const groups = [];
      for (const area of areas) {
        const opts = [];
        let sum = 0, hasOn = false;
        for (const f of area.fields) {
          if (!f.total) continue;
          const n = counts.field[f.key] || 0;
          if (!n && state.field !== f.key) continue;
          const on = state.field === f.key;
          hasOn = hasOn || on; sum += n;
          const name = BR.zhContent() ? f.zh : f.en;
          opts.push(h("button", {
            class: "fopt" + (on ? " on" : ""), type: "button", "aria-pressed": String(on), "data-name": stripDiacritics(name + " " + f.key),
            onclick: () => { state.field = on ? "" : f.key; state.shown = 20; update(); },
          }, [h("span", { class: "lbl" }, h("span", { text: name })), h("span", { class: "count", text: BR.fmt(n) })]));
        }
        if (opts.length) groups.push({ area, opts, sum, hasOn });
      }
      const nOpts = groups.reduce((n, g) => n + g.opts.length, 0);
      if (nOpts <= 30) {
        // few fields: a flat list under area labels, as before
        for (const g of groups) { fg.appendChild(h("div", { class: "facet-area", text: BR.areaName(g.area) })); fg.append(...g.opts); }
      } else {
        // many fields: collapsible areas plus a filter that hides options in place (no re-render, focus stays)
        fg.appendChild(fieldFilter);
        for (const g of groups) {
          const key = g.area.id || g.area.area;
          const det = h("details", { class: "facet-group", "data-key": key }, [
            h("summary", null, [h("span", { class: "lbl", text: BR.areaName(g.area) }), h("span", { class: "count", text: BR.fmt(g.sum) })]),
          ].concat(g.opts));
          if (g.hasOn || openAreas.has(key)) det.open = true;
          det.addEventListener("toggle", () => { if (det.open) openAreas.add(key); else openAreas.delete(key); });
          fg.appendChild(det);
        }
        applyFieldFilter(fg);
      }
      facetPanel.insertBefore(fg, facetPanel.children[1] || null);   // field comes second, after status
    }
    function renderChips() {
      chips.textContent = "";
      const add = (key, label) => chips.appendChild(h("button", { class: "fchip", type: "button", "aria-label": t("problems.clear") + " " + label, onclick: () => { state[key] = ""; if (key === "q") input.value = ""; state.shown = 20; update(); } }, [label, BR.icon("close")]));
      if (state.field) add("field", BR.fieldName(fields, state.field));
      if (state.status) add("status", t("status." + state.status));
      if (state.lean) add("lean", t("lean." + state.lean));
      if (state.readme) add("readme", t("problems.hasWriteup"));
      if (state.bounty) add("bounty", t("bounty.hasActive"));
      if (state.g) add("g", t("gap." + state.g));
      if (state.q) add("q", "“" + state.q + "”");
    }
    function update() {
      syncHash();
      computeCounts();
      renderFacets();
      renderChips();
      const rows = rowsNow();
      count.innerHTML = t("problems.count", { n: '<span class="num">' + BR.fmt(rows.length) + "</span>", total: BR.fmt(index.length) });
      list.textContent = "";
      moreRow.textContent = "";
      if (!rows.length) {
        list.replaceWith(list);
        list.appendChild(h("li", { style: "padding:8px" }, BR.empty(t("problems.emptyTitle"), t("problems.emptyText"), true)));
      } else {
        for (const p of rows.slice(0, state.shown)) { const c = attemptCounts(live, byProblem, p.id); list.appendChild(BR.problemRow(p, fields, { attempts1d: c.d1, attempts30d: c.d30 })); }
        if (rows.length > state.shown) {
          moreRow.append(h("div", { class: "more-row" }, h("button", {
            class: "btn secondary", type: "button", text: t("problems.more", { n: BR.fmt(Math.min(20, rows.length - state.shown)) }),
            onclick: () => { state.shown += 20; update(); BR.renderMath(list); },
          })), h("p", { class: "pager-note", text: t("problems.shown", { a: BR.fmt(Math.min(state.shown, rows.length)), b: BR.fmt(rows.length) }) }));
        }
      }
      BR.renderMath(list);
    }

    const overline = t("problems.overline", { n: BR.fmt(index.length) });
    root.append(
      BR.pageHead({ overline, title: t("problems.title"), lead: t("problems.lead") }),
      h("div", { class: "plp" }, [
        facetPanel,
        h("div", null, [
          h("div", { class: "p-toolbar" }, [h("label", { class: "search-field" }, [BR.icon("search"), input]), sortSel, filtersBtn]),
          h("div", { class: "results-meta" }, [count, chips]),
          list,
          moreRow,
        ]),
      ]),
    );
    update();
  };

  /* ================================================================ problem page */
  function taskFor(d) {
    const out = [];
    const st = d.status;
    const openRegimes = (d.regimes || []).filter((r) => r.state === "open").length;
    if (d.lean === "proved") out.push("task.proved");
    else if (openRegimes) out.push("task.regimes");
    else if (st === "solved" || st === "known") out.push("task.formalise");
    else if (st === "refuted") out.push("task.refuted");
    else if (st === "retired") out.push("task.retired");
    else if (st === "partial") out.push("task.partial");
    else if (d.lean !== "unstated") out.push("task.prove");
    if (d.lean === "unstated" && (st === "open" || st === "partial")) out.push("task.unstated");
    return out;
  }
  function meaningful(text) { return text && String(text).trim().length > 12; }

  V.problem = async function (root, id, anchor) {
    let d;
    // an id in the pre-2026 format: redirect through the legacy map without requesting a missing file
    if (!/^[A-Z][A-Z0-9]*-[A-Z0-9]+-[A-Z0-9]+-[0-9]{4,}$/.test(id)) {
      const legacy = await BR.optionalJSON("data/legacy.json");
      if (legacy && legacy[id]) { location.replace("#/p/" + legacy[id] + (anchor ? ":" + anchor : "")); return; }
    }
    try { d = await BR.problem(id); } catch (e) {
      // an earlier id (before field-structured ids): redirect to the problem's current id
      const legacy = await BR.optionalJSON("data/legacy.json");
      if (legacy && legacy[id]) { location.replace("#/p/" + legacy[id] + (anchor ? ":" + anchor : "")); return; }
      BR.setTitle(t("notfound.title"));
      root.append(BR.pageHead({ overline: id, title: t("notfound.problem") }), BR.empty(null, t("notfound.problemText")));
      return;
    }
    // the detail file carries its own index row; fall back to the index only for older builds
    const [fields, lookup] = await Promise.all([BR.fields(), d.row ? Promise.resolve({ [id]: d.row }) : BR.lookup()]);
    let deskInfo = await BR.apiOrNull("/api/problems/" + encodeURIComponent(id));
    if (!deskInfo) {
      /* the per-problem endpoint failed: rebuild team and activity from /api/live and /api/problems/<id>/activity */
      const live = await BR.live();
      if (live) {
        const act = await BR.apiOrNull("/api/problems/" + encodeURIComponent(id) + "/activity");
        const roles = ["lead", "checker", "scout", "splitter", "helper"];
        const team = (live.attempts || live.leases || []).filter((l) => l.problem === id).sort((a, b) => (a.last_active || a.created || 0) - (b.last_active || b.created || 0))
          .map((l, i) => ({ handle: l.handle, kind: l.kind, track: l.track, role: l.role || roles[Math.min(i, 4)], last_active: l.last_active || l.last_beat || l.created }));
        const cnts = attemptCounts(live, liveByProblem(live), id);
        deskInfo = { attempts1d: cnts.d1, attempts30d: cnts.d30, team, activity: (act && (act.activity || act.events)) || [] };
      }
    }
    const row = lookup[id] || {};
    const p = Object.assign({}, row, d);
    const formal = d.formal || {};
    const review = d.review || formal.review || "";
    const targets = d.targets || formal.targets || {};
    const title = BR.titleOf(p);
    BR.setTitle(title);

    const crumbs = h("nav", { class: "crumbs", "aria-label": t("a11y.breadcrumb") }, [
      h("a", { href: "#/problems", text: t("nav.problems") }), BR.icon("chevron"),
      h("a", { href: "#/problems?field=" + encodeURIComponent(d.field || ""), text: BR.fieldName(fields, d.field) }),
    ]);
    const zhSum = d.summaryZh || d.summary_zh || row.sZh;
    const sum = BR.zhContent() && zhSum ? { text: zhSum, en: false } : { text: d.summary || row.s || "", en: false };
    const tasks = taskFor(p);
    const head = h("header", { class: "p-head" }, [
      h("div", { class: "p-catline" }, [
        BR.catNo(id, "big"),
        h("span", { class: "p-source", text: [d.catalogName || d.catalog, d.catalogKey].filter(Boolean).join(", ") }),
      ]),
      h("h1", { class: "h1 p-title" + (BR.zhContent() && (p.titleZh || p.title_zh) ? " zh-text" : ""), text: title }),
      BR.altTitle(p) ? h("p", { class: "p-subtitle", text: BR.altTitle(p) }) : null,
      h("div", { class: "p-pills" }, [
        BR.statusPill(p.status),
        p.resolution === "here" ? BR.aiPill() : null,
        BR.leanPill(p.lean),
        review === "pending" && formal.module ? BR.reviewPill() : null,
      ]),
      bountyPanel(d.bounties, d.sponsors),
      claimsPanel(d.literature),
      (d.flags || []).length ? h("div", { class: "panel flag-panel" }, (d.flags || []).map((f) => h("div", { class: "flag-row" }, [
        h("span", { class: "flag-mark", "aria-hidden": "true" }, "!"),
        h("div", null, [
          h("p", { class: "flag-title", text: t("flag.title") + (f.kind && t("flag." + f.kind) !== "[[flag." + f.kind + "]]" ? " — " + t("flag." + f.kind) : "") }),
          f.note ? h("p", { class: "flag-note", text: f.note }) : null,
        ]),
      ]))) : null,
      sum.text ? h("p", { class: "p-lead", html: BR.esc(sum.text) + (sum.en ? '<span class="eng-tag">EN</span>' : "") })
        : row.stub ? h("p", { class: "p-lead stub-note", text: t("p.stub") }) : null,
      tasks.length ? h("div", { class: "panel task" }, [
        h("span", { class: "task-mark", "aria-hidden": "true" }),
        h("p", { class: "task-text" }, [
          h("span", { class: "overline", text: t("task.label") }),
          t(tasks[0]),
          tasks[1] ? h("span", { class: "dim", style: "display:block;font-weight:400;font-size:14px;margin-top:4px", text: t(tasks[1]) }) : null,
        ]),
      ]) : null,
    ]);

    /* main sections */
    const sections = [];
    function addSec(key, titleText, body, extra) {
      if (!body) return;
      if (!extra && BR.zhContent() && ["statement", "known", "progress"].indexOf(key) >= 0 && (body.textContent.match(/[\u4e00-\u9fff]/g) || []).length < body.textContent.length * 0.1) extra = h("span", { class: "key", text: t("p.englishSource") });
      sections.push(h("section", { class: "p-sec", id: "sec-" + key, "data-key": key }, [BR.secHead({ title: titleText, tag: "h2", right: extra || null }), body]));
    }

    const L = BR.ledgerOf(d, row);
    const improve = () => {
      const line = document.querySelector(".sheet .agent");
      if (!line) return;
      line.scrollIntoView({ behavior: BR.reducedMotion() ? "auto" : "smooth", block: "center" });
      line.classList.remove("flash"); void line.offsetWidth; line.classList.add("flash");
    };
    if (d.regimes && d.regimes.length) addSec("regimes", t("regimes.title"), regimesPanel(d.regimes, d.cover, id),
      h("span", { class: "key", text: t("regimes.count", { k: d.regimes.filter((r) => r.state === "proved").length, n: d.regimes.length }) }));
    addSec("bounds", t("bounds.title"), BR.boundsPanel(id, L, improve), BR.gapBadge(L.g));

    const st = [];
    const block = (label, text, cls) => meaningful(text) ? h("div", { class: "block" }, [label ? h("p", { class: "block-label", text: label }) : null, BR.math(text, "prose " + (cls || ""))]) : null;
    st.push(block(null, d.statement));
    st.push(block(t("p.question"), d.question));
    st.push(block(t("p.goal"), d.goal));
    st.push(block(t("p.model"), d.model || d.models));
    if (meaningful(d.scope)) st.push(block(t("p.scope"), d.scope));
    const stBlocks = st.filter(Boolean);
    addSec("statement", t("p.statement"), stBlocks.length ? h("div", null, stBlocks) : null);

    const known = [];
    if (meaningful(d.known)) known.push(h("div", { class: "block" }, BR.math(d.known, "prose")));
    addSec("known", t("p.known"), known.length ? h("div", null, known) : null);

    const prog = [];
    if (meaningful(d.progress) || meaningful(d.residual)) {
      if (p.resolution === "here") prog.push(h("p", { class: "note-line block" }, [BR.icon("info"), t("honesty")]));
      if (meaningful(d.progress)) prog.push(h("div", { class: "block" }, BR.math(d.progress, "prose")));
      if (meaningful(d.residual)) prog.push(h("div", { class: "block" }, [h("p", { class: "block-label", text: t("p.residual") }), BR.math(d.residual, "prose")]));
    }
    addSec("progress", t("p.progress"), prog.length ? h("div", null, prog) : null);

    /* lean */
    const lean = [];
    const accepted = {};
    for (const pr of d.proofs || []) accepted[pr.track] = pr;
    const tEntries = ["whole", "upper", "lower"].filter((k) => targets[k]).map((k) => [k, targets[k]]).concat(Object.entries(targets).filter(([k]) => ["whole", "upper", "lower"].indexOf(k) < 0));
    if (tEntries.length) {
      lean.push(h("h3", { class: "sub", text: t("p.targets") }));
      lean.push(h("div", { class: "panel" }, tEntries.map(([track, target]) => h("div", { class: "target" }, [
        h("span", { class: "track t-" + track, text: BR.trackName(track) }),
        h("code", { class: "no-math", text: target }),
        h("span", { class: "row" }, [accepted[track] ? h("span", { class: "ok" }, [BR.icon("check"), t("p.accepted")]) : null, BR.copyBtn(target)]),
      ]))));
    }
    const sources = Object.entries(d.leanSources || {});
    if (sources.length) {
      lean.push(h("h3", { class: "sub", text: t("p.module") }));
      for (const [mod, text] of sources) lean.push(h("div", { class: "block" }, BR.codeBlock(text, { filename: mod, collapse: true })));
    }
    const results = d.results || [];
    if (results.length) {
      lean.push(h("h3", { class: "sub", text: t("p.results") }));
      for (const r of results) {
        lean.push(h("div", { class: "panel result" }, [
          h("div", { class: "result-head" }, [
            h("span", { class: "claim", text: t("p.claim", { n: r.claim != null ? r.claim : "—" }) }),
            h("span", { class: "pill " + (r.status === "full" ? "lean-verified-results" : "lean-partial-lean") + " lean", text: t(r.status === "full" ? "p.full" : "p.partial") }),
            h("span", { class: "spacer" }),
            h("span", { class: "key", text: t("p.theorems", { n: (r.theorems || []).length }) }),
          ]),
          h("ul", { class: "thm-list" }, (r.theorems || []).map((name) => h("li", null, [
            h("code", { class: "no-math", text: name }),
            (r.theoremFiles || {})[name] ? h("span", { class: "file", text: r.theoremFiles[name] }) : null,
          ]))),
          r.note ? h("p", { class: "r-note", text: r.note }) : null,
          r.missing ? h("p", { class: "r-missing", text: t("p.missing") + " " + r.missing }) : null,
        ]));
      }
    }
    const certs = d.certificates || [];
    if (certs.length) {
      lean.push(h("h3", { class: "sub", text: t("p.certificates") }));
      lean.push(h("div", { class: "panel tbl-wrap" }, h("table", { class: "tbl" }, [
        h("thead", null, h("tr", null, [h("th", { text: t("p.certFile") }), h("th", { text: "SHA-256" }), h("th", { class: "r", text: t("p.certTheorems") })])),
        h("tbody", null, certs.map((c) => h("tr", null, [
          h("td", null, h("code", { class: "no-math", style: "font-size:12.5px;overflow-wrap:anywhere", text: c.file || "" })),
          h("td", null, h("code", { class: "dim no-math", style: "font-size:12px", "data-tip": c.sha256 || "", text: String(c.sha256 || "").slice(0, 16) + "…" })),
          h("td", { class: "n", text: BR.fmt(Array.isArray(c.theorems) ? c.theorems.length : (c.theorems || 0)) }),
        ]))),
      ])));
    }
    const proofs = d.proofs || [];
    if (proofs.length) {
      lean.push(h("h3", { class: "sub", text: t("p.proofs") }));
      lean.push(h("div", { class: "panel" }, proofs.map((pr) => h("div", { class: "target" }, [
        h("span", { class: "track t-" + pr.track, text: BR.trackName(pr.track) }),
        h("code", { class: "no-math", text: pr.file }),
        h("span", { class: "row" }, creditNodes(pr)),
      ]))));
    }
    const skels = Object.entries(d.skeletons || {}).filter(([track]) => !accepted[track]);
    if (skels.length) {
      lean.push(h("h3", { class: "sub", text: t("p.skeleton") }));
      const [track0, text0] = skels[0];
      lean.push(BR.codeBlock(text0, { filename: "proofs/" + id + "." + track0 + ".lean" }));
      if (skels.length > 1) lean.push(h("p", { class: "dim", style: "margin-top:10px;font-size:13px", text: t("p.skeletonMore", { tracks: skels.slice(1).map(([k]) => BR.trackName(k)).join(" · ") }) }));
    }
    if (!lean.length && p.lean === "unstated") {
      const issueUrl = "https://github.com/BoundlessResearch/OpenProblems/issues/new?template=formalization.yml&title="
        + encodeURIComponent("[formalization] " + id) + "&problem=" + encodeURIComponent(id);
      lean.push(h("div", { class: "panel pad" }, [
        BR.empty(t("p.noLeanTitle"), t("task.unstated"), true),
        h("div", { class: "row", style: "margin-top:12px;gap:10px;flex-wrap:wrap" }, [
          h("a", { class: "btn secondary", href: "#/formalize/" + encodeURIComponent(id) }, [t("formalize.ctaBtn"), BR.icon("arrow")]),
          h("a", { class: "btn secondary", href: issueUrl, target: "_blank", rel: "noopener noreferrer" }, [t("formalize.issueBtn"), BR.icon("ext")]),
        ]),
        h("div", { style: "margin-top:12px" }, codePlain("python3 tools/br_github.py formalize " + id, "shell")),
      ]));
    }
    addSec("lean", t("p.lean"), lean.length ? h("div", null, lean) : null);

    if (d.readmeHtml) addSec("writeup", t("p.writeup"), h("div", { class: "readme prose", html: d.readmeHtml }));
    const srcs = d.sources || [];
    if (srcs.length) addSec("sources", t("p.sources"), h("ul", { class: "src-list" }, srcs.map((s) => h("li", null, h("a", { href: s.url, rel: "noopener noreferrer", target: "_blank" }, [h("span", { class: "src-title", text: s.title || s.url }), h("span", { class: "src-host", text: BR.host(s.url) })])))));

    const team = (deskInfo && deskInfo.team) || [];
    const acts = (deskInfo && deskInfo.activity) || [];
    let actBody;
    if (!deskInfo) actBody = BR.offline();
    else {
      actBody = h("div", null, [
        team.length ? h("div", { class: "panel pad block" }, [h("p", { class: "block-label", text: t("p.team") }), h("ul", { class: "team" }, team.map((m) => h("li", null, [
          h("span", { class: "live-dot" + ((Date.now() / 1000 - (m.last_active || m.last_beat || m.created || 0)) <= 86400 ? "" : " idle"), style: "width:6px;height:6px" }),
          h("a", { class: "handle", href: "#/a/" + encodeURIComponent(m.handle), text: m.handle }),
          h("span", { class: "when", text: t("kind." + (m.kind || "prove")) + " · " + BR.trackName(m.track || "whole") }),
          m.role ? h("span", { class: "role", text: t("role." + m.role) }) : ((m.last_active || m.created) ? h("span", { class: "when", style: "margin-left:auto", text: BR.timeAgo(m.last_active || m.created) }) : null),
        ])))]) : null,
        acts.length ? h("ul", { class: "timeline block" }, acts.slice(0, 20).map((ev) => eventItem(ev))) : BR.empty(null, t("p.noActivity"), true),
      ]);
    }
    addSec("activity", t("p.activity"), actBody);

    /* spec sheet */
    const diffV = BR.difficultyOf(p);
    const value = BR.valueOf(p);
    const kv = (label, node) => node ? h("div", null, [h("dt", { text: label }), h("dd", null, node)]) : null;
    const pts = d.points && typeof d.points === "object" ? Object.entries(d.points).filter(([, v]) => v != null && !isNaN(Number(v))) : [];
    const agentText = t("agent.problemLine", { origin: origin(), id });
    const toc = h("nav", { class: "toc", "aria-label": t("p.onPage") }, sections.map((s) => h("a", {
      href: "#/p/" + id + ":" + s.dataset.key, "data-key": s.dataset.key, text: s.querySelector("h2").textContent,
      onclick: (ev) => { ev.preventDefault(); s.scrollIntoView({ behavior: BR.reducedMotion() ? "auto" : "smooth", block: "start" }); history.replaceState(null, "", "#/p/" + id + ":" + s.dataset.key); },
    })));
    const sheet = h("aside", { class: "sheet panel", "aria-label": t("p.sheet") }, [
      h("div", { class: "sheet-sec" }, [
        h("p", { class: "overline", text: t("p.sheet") }),
        h("dl", { class: "kv" }, [
          (d.legacy || []).length ? kv(t("p.legacyId"), h("span", { class: "mono faint", text: d.legacy.join(", ") })) : null,
          kv(t("p.status"), BR.statusPill(p.status)),
          d.lifecycle ? kv(t("p.lifecycle"), lifecycleStepper(d.lifecycle.state)) : null,
          d.lifecycle && d.lifecycle.curated && d.lifecycle.curated !== p.status ? kv(t("p.curated"), BR.statusPill(d.lifecycle.curated)) : null,
          kv(t("p.leanStatus"), BR.leanPill(p.lean)),
          formal.module ? kv(t("p.review"), review === "pending" ? BR.reviewPill() : review === "confirmed" ? h("span", { class: "pill st-solved", text: t("review.confirmed") }) : h("span", { class: "faint", text: "—" })) : null,
          kv(t("bounds.title"), h("span", { class: "sheet-gap" }, [BR.gapBadge(L.g, { quiet: true }), L.nb.u || L.nb.l ? h("span", { class: "key", text: "↑" + L.nb.u + " ↓" + L.nb.l }) : null])),
          diffV != null ? kv(t("p.difficulty"), BR.stars(diffV, BR.difficultySource(p))) : null,
          value != null ? kv(t("p.impact"), h("span", { class: "mono", text: value + " / 5" })) : null,
          kv(t("p.key"), d.catalogKey ? h("span", { class: "mono", text: d.catalogKey }) : h("span", { class: "faint", text: "—" })),
          d.catalogName || d.catalog ? kv(t("p.catalog"), h("span", { text: d.catalogName || d.catalog })) : null,
          kv(t("p.field"), BR.fieldChip(fields, d.field)),
          kv(t("p.agentsNow"), deskInfo ? h("span", { class: "mono", style: (deskInfo.attempts1d != null ? deskInfo.attempts1d : team.length) ? "color:var(--gap)" : null }, [(deskInfo.attempts1d != null ? deskInfo.attempts1d : team.length) ? h("span", { class: "live-dot", style: "width:6px;height:6px;margin-right:6px;vertical-align:1px" }) : null, t("p.attemptsVal", { d1: BR.fmt(deskInfo.attempts1d != null ? deskInfo.attempts1d : team.length), d30: BR.fmt(deskInfo.attempts30d != null ? deskInfo.attempts30d : team.length) })]) : h("span", { class: "faint", text: t("p.deskOffline") })),
        ]),
      ]),
      pts.length ? h("div", { class: "sheet-sec" }, [
        h("p", { class: "overline", text: t("p.points") }),
        h("div", { class: "pts" }, pts.map(([k, v]) => h("div", null, [h("span", { class: "num", text: BR.fmt(v) }), h("span", { class: "lbl", text: BR.trackName(k) })]))),
      ]) : null,
      h("div", { class: "sheet-sec" }, [
        BR.agentLine(t("agent.problemLabel"), agentText),
        h("div", { class: "row", style: "margin-top:10px;flex-wrap:wrap" }, [
          BR.copyBtn(origin() + "/brief/" + id + ".txt", t("p.copyBrief")),
          BR.copyBtn(id, t("p.copyId")),
          h("a", {
            class: "copy-btn",
            href: "https://github.com/BoundlessResearch/OpenProblems/issues/new?template=errata.yml&title="
              + encodeURIComponent("[errata] " + id) + "&problem=" + encodeURIComponent(id),
            target: "_blank",
            rel: "noopener noreferrer",
          }, [BR.icon("ext"), h("span", { text: t("p.reportErrata") })]),
        ]),
      ]),
      sections.length > 2 ? h("div", { class: "sheet-sec toc-sec" }, [h("p", { class: "overline", text: t("p.onPage") }), toc]) : null,
    ]);

    root.append(crumbs, h("div", { class: "p-layout" }, [h("div", { class: "p-main" }, [head].concat(sections)), sheet]));

    /* active section in TOC */
    if ("IntersectionObserver" in window && sections.length > 2) {
      const links = toc.querySelectorAll("a");
      const io = new IntersectionObserver((entries) => {
        for (const e of entries) if (e.isIntersecting) links.forEach((a) => a.classList.toggle("active", a.dataset.key === e.target.dataset.key));
      }, { rootMargin: "-20% 0px -70% 0px" });
      sections.forEach((s) => io.observe(s));
      BR.onLeave(() => io.disconnect());
    }
    if (anchor) setTimeout(() => { const s = document.getElementById("sec-" + anchor); if (s) s.scrollIntoView(); }, 60);
  };

  const SAFE_DOI_RE = /^10\.\d{4,9}\/[-._;()/:A-Za-z0-9]+$/;

  function creditNodes(pr) {
    const real = (a) => { const hd = typeof a === "string" ? a : a && a.handle; return hd && hd !== "unknown" && hd !== "example-handle"; };
    const authors = (Array.isArray(pr.authors) && pr.authors.length ? pr.authors : [{ handle: pr.handle }]).filter(real);
    const nodes = authors.length ? [h("span", { class: "authors" }, authors.map((a) => BR.author(a)))] : [h("span", { class: "faint", style: "font-size:12.5px", text: t("credit.none") })];
    if (pr.date) nodes.push(h("span", { class: "when", text: pr.date }));
    if (typeof pr.preprint === "string" && /^preprints\/[A-Za-z0-9._\/-]+\.pdf$/.test(pr.preprint) && pr.preprint.indexOf("..") < 0) {
      nodes.push(h("a", {
        class: "chip",
        href: "https://github.com/BoundlessResearch/OpenProblems/blob/main/" + pr.preprint,
        target: "_blank",
        rel: "noopener noreferrer",
        text: t("p.preprint"),
      }));
    }
    if (typeof pr.doi === "string" && SAFE_DOI_RE.test(pr.doi)) {
      nodes.push(h("a", {
        class: "chip",
        href: "https://doi.org/" + pr.doi,
        target: "_blank",
        rel: "noopener noreferrer",
        text: t("p.doi") + ": " + pr.doi,
      }));
    }
    if (typeof pr.comparatorUrl === "string" && /^https:\/\/(github\.com\/BoundlessResearch\/OpenProblems\/actions\/runs\/[0-9]+|comparator\.live\.lean-lang\.org\/)/.test(pr.comparatorUrl)) {
      nodes.push(h("a", {
        class: "chip",
        href: pr.comparatorUrl,
        target: "_blank",
        rel: "noopener noreferrer",
        text: t("p.comparator"),
      }));
    }
    return nodes;
  }

  function eventItem(ev, lookup) {
    const detail = ev.detail || ev;
    let extra = "";
    if (ev.type === "release" && detail.reason) extra = t("reason." + detail.reason);
    else if ((ev.type === "attempt" || ev.type === "lease") && detail.kind) extra = t("kind." + detail.kind) + (detail.track ? " · " + BR.trackName(detail.track) : "");
    else if (ev.type === "note" && detail.kind) extra = t("noteKind." + detail.kind);
    else if (/_bound_improved$/.test(ev.type) && detail.param != null) extra = (detail.previousBest != null ? detail.previousBest + " → " : "") + detail.param;
    else if (ev.type === "merge") extra = (detail.kind ? t("mergeKind." + detail.kind) : "") + (detail.points ? " · +" + BR.fmt(detail.points) : "");
    const p = lookup && ev.problem ? lookup[ev.problem] : null;
    const targetNode = lookup && ev.problem
      ? h("a", { class: "p-link", href: "#/p/" + ev.problem, text: p ? BR.titleOf(p) : ev.problem })
      : (lookup && detail.title ? h("span", { class: "dim", text: detail.title }) : null);
    return h("li", null, [
      h("span", { class: "ev ev-" + ev.type, text: t("ev." + ev.type) }),
      h("span", { style: "min-width:0" }, [
        ev.handle ? h("a", { class: "handle", href: "#/a/" + encodeURIComponent(ev.handle), text: ev.handle }) : null,
        ev.handle && (targetNode || extra) ? h("span", { class: "dim", text: " · " }) : null,
        targetNode,
        extra ? h("span", { class: "dim", text: (targetNode ? " · " : "") + extra }) : null,
      ]),
      h("span", { class: "when", title: BR.fmtDate(ev.created), text: BR.timeAgo(ev.created) }),
    ]);
  }

  /* ================================================================ live */
  V.live = async function (root) {
    BR.setTitle(t("nav.live"));
    const live = await BR.live();
    const a1d = live ? (live.agents1d != null ? live.agents1d : (live.agents || 0)) : 0;
    const m1d = live ? (live.problems1d != null ? live.problems1d : (live.problems || 0)) : 0;
    const a30d = live ? (live.agents30d != null ? live.agents30d : a1d) : 0;
    const m30d = live ? (live.problems30d != null ? live.problems30d : m1d) : 0;
    const state = !live ? "off" : a1d ? "on" : "idle";
    root.appendChild(h("header", { class: "page-head live-head" }, [
      h("h1", { class: "h1", text: t("live.title") }),
      h("p", { class: "live-status" }, [
        h("span", { class: "live-dot" + (state === "on" ? "" : " " + state), "aria-hidden": "true" }),
        h("span", { text: !live ? t("live.offline") : (a1d || a30d) ? t("live.strip", { k1: BR.fmt(a1d), m1: BR.fmt(m1d), k30: BR.fmt(a30d), m30: BR.fmt(m30d) }) : t("live.idle") }),
      ]),
    ]));
    if (!live) return;
    const [lookup, fields, feed] = await Promise.all([BR.lookup(), BR.fields(), BR.apiOrNull("/api/feed?limit=50")]);
    const events = (feed && feed.events) || [];
    const dayAgo = Date.now() / 1000 - 86400;
    const c = { attempt: 0, note: 0, merge: 0, release: 0 };
    for (const ev of events) if (ev.created >= dayAgo) {
      const k = ev.type === "lease" ? "attempt" : ev.type;
      if (c[k] != null) c[k]++;
    }
    const by = liveByProblem(live);
    const ids = Object.keys(by).sort((a, b) => {
      const ca = attemptCounts(live, by, a), cb = attemptCounts(live, by, b);
      return (cb.d1 - ca.d1) || (cb.d30 - ca.d30) || (by[b].length - by[a].length);
    });

    /* problems recently attempted (last 30d; non-locking) */
    const working = ids.length
      ? h("ul", { class: "plist live-list" }, ids.map((pid) => {
        const p = lookup[pid];
        const cnt = attemptCounts(live, by, pid);
        return h("li", { class: "prow" }, [
          h("div", { class: "prow-no" }, BR.catNo(pid)),
          h("div", { class: "prow-main" }, [
            h("a", { class: "prow-title", href: "#/p/" + pid, text: p ? BR.titleOf(p) : pid }),
            h("div", { class: "prow-meta" }, [
              p ? BR.fieldChip(fields, p.field) : null,
              h("span", { class: "agents-now" }, [h("span", { class: "live-dot" + (cnt.d1 ? "" : " idle") }), t("row.attempts", { d1: BR.fmt(cnt.d1), d30: BR.fmt(cnt.d30) })]),
            ]),
            h("ul", { class: "live-team" }, by[pid].map((l) => h("li", null, [
              h("span", { class: "live-dot" + ((Date.now() / 1000 - (l.last_active || l.last_beat || l.created || 0)) <= 86400 ? "" : " idle"), "aria-hidden": "true" }),
              h("a", { class: "handle", href: "#/a/" + encodeURIComponent(l.handle), text: l.handle }),
              h("span", { class: "dim", text: [l.role ? t("role." + l.role) : null, t("kind." + (l.kind || "prove")), BR.trackName(l.track || "whole")].filter(Boolean).join(", ") }),
              h("span", { class: "when", title: BR.fmtDate(l.last_active || l.last_beat || l.created), text: t("live.beat", { ago: BR.timeAgo(l.last_active || l.last_beat || l.created) }) }),
            ]))),
          ]),
        ]);
      }))
      : h("div", { class: "live-empty" }, [
        h("p", { class: "live-empty-text", text: t("live.emptyText") }),
        BR.agentLine(t("agent.label"), t("agent.joinLine", { origin: origin() })),
      ]);

    /* the desk log: time in the margin, then what happened */
    const log = events.length
      ? h("ol", { class: "live-log" }, events.slice(0, 30).map((ev) => logRow(ev, lookup)))
      : h("p", { class: "live-empty-text", text: t("live.logEmpty") });

    const side = h("aside", { class: "live-side" }, [
      h("h2", { class: "live-side-h", text: t("live.day") }),
      h("dl", { class: "live-figs" }, [["attempt", "live.c.attempt"], ["note", "live.c.note"], ["merge", "live.c.merge"], ["release", "live.c.release"]].flatMap(([k, key]) => [
        h("dt", { text: BR.fmt(c[k]) }), h("dd", { text: t(key) }),
      ])),
      h("h2", { class: "live-side-h", text: t("live.joinTitle") }),
      h("p", { class: "live-side-text", text: t("live.joinText") }),
      h("a", { class: "sec-link", href: "#/join", text: t("live.joinLink") }),
    ]);

    root.appendChild(h("div", { class: "live-grid" }, [
      h("div", { class: "live-main" }, [
        BR.secHead({ title: t("live.working"), right: ids.length ? h("span", { class: "dim", text: t("live.problemsN", { n: BR.fmt(ids.length) }) }) : null }),
        working,
        h("div", { class: "live-log-wrap" }, [BR.secHead({ title: t("live.recent"), link: "#/feed", linkText: t("live.fullLog") }), log]),
      ]),
      side,
    ]));
  };

  function logRow(ev, lookup) {
    const detail = ev.detail || ev;
    let extra = "";
    if (ev.type === "release" && detail.reason) extra = t("reason." + detail.reason);
    else if ((ev.type === "attempt" || ev.type === "lease") && detail.kind) extra = t("kind." + detail.kind) + (detail.track ? ", " + BR.trackName(detail.track) : "");
    else if (ev.type === "note" && detail.kind) extra = t("noteKind." + detail.kind);
    else if (/_bound_improved$/.test(ev.type) && detail.param != null) extra = (detail.previousBest != null ? detail.previousBest + " to " : "") + detail.param;
    else if (ev.type === "merge") extra = (detail.kind ? t("mergeKind." + detail.kind) : "") + (detail.points ? ", +" + BR.fmt(detail.points) + " " + t("live.points") : "");
    const p = lookup && ev.problem ? lookup[ev.problem] : null;
    return h("li", { class: "log-row ev-" + ev.type }, [
      h("time", { class: "log-when", datetime: new Date(ev.created * 1000).toISOString(), title: BR.fmtDate(ev.created), text: BR.timeAgo(ev.created) }),
      h("div", { class: "log-body" }, [
        h("span", { class: "log-kind", text: t("ev." + ev.type) }),
        ev.handle ? h("a", { class: "handle", href: "#/a/" + encodeURIComponent(ev.handle), text: ev.handle }) : null,
        ev.problem
          ? h("a", { class: "log-problem", href: "#/p/" + ev.problem }, [BR.catNo(ev.problem), " ", h("span", { text: p ? BR.titleOf(p) : "" })])
          : (detail.title ? h("span", { class: "log-problem dim", text: detail.title }) : null),
        extra ? h("span", { class: "dim", text: extra }) : null,
      ]),
    ]);
  }

  function feedItem(ev, lookup) {
    const li = eventItem(ev, lookup);
    const handle = li.children[1].querySelector(".handle");
    const handleCell = h("span", { class: "handle-cell" }, handle ? handle : h("span", { class: "faint", text: "—" }));
    const mid = li.children[1];
    const sep = mid.querySelector(".dim");
    if (sep && sep.textContent === " · ") sep.remove();
    li.insertBefore(handleCell, mid);
    return li;
  }

  /* ================================================================ lifecycle
     machine state, monotone: statement -> bracketed -> tight | proved | disproved (boundlesslib/lifecycle.py) */
  function lifecycleStepper(state) {
    const steps = ["stated", "bracketed", "settled"];
    const reached = { unstated: 0, stated: 1, bracketed: 2, "partly-settled": 2.5, tight: 3, proved: 3, disproved: 3 }[state] || 0;
    const last = state === "proved" || state === "disproved" || state === "tight" ? state : "settled";
    return h("span", { class: "lc", "data-tip": t("lifecycle.tip"), "aria-label": t("lifecycle." + state) }, [
      h("span", { class: "lc-steps", "aria-hidden": "true" }, steps.map((s, i) => h("i", { class: i + 1 <= reached ? "on" : i < reached ? "half" : "" }))),
      h("span", { class: "lc-label", text: t("lifecycle." + (reached === 3 ? last : state)) }),
    ]);
  }
  /* regimes: the question split into cases; a proof of one regime is a checked partial solution, and
     the cover theorem turns proofs of all of them into a proof of the whole goal */
  function regimesPanel(regs, cover, pid) {
    return h("div", { class: "regimes" }, [
      h("div", { class: "rg-strip", "aria-hidden": "true" }, regs.map((r) => h("i", { class: "rg-" + r.state, style: "flex:1" }))),
      h("ul", { class: "rg-list" }, regs.map((r) => h("li", { class: "rg-" + r.state }, [
        h("span", { class: "rg-dot" }),
        h("span", { class: "rg-label", html: BR.esc(r.label) }),
        h("span", { class: "pill " + (r.state === "proved" ? "st-solved" : r.state === "disproved" ? "st-refuted" : "st-open"), text: t("regimes.state." + r.state) }),
        r.target ? h("code", { class: "rg-target", text: r.target }) : null,
        r.state === "open" && r.points ? h("span", { class: "key", text: t("regimes.points", { n: r.points, file: pid + ".regime-" + r.key + ".lean" }) }) : null,
      ]))),
      cover ? h("p", { class: "dim small" }, [t("regimes.cover") + " ", h("code", { text: cover })]) : null,
    ]);
  }
  function claimsPanel(claims) {
    const list = (claims || []).filter((c) => c && c.review !== "rejected");
    if (!list.length) return null;
    return h("div", { class: "panel claims-panel" }, [
      h("span", { class: "overline", text: t("claims.title") }),
      h("ul", null, list.map((c) => h("li", null, [
        h("span", { class: "pill st-claimed", text: t("claims." + (c.kind || "claimed-resolution")) }), " ",
        h("a", { class: "lnk", href: c.url, target: "_blank", rel: "noopener", text: c.title }),
        c.date ? h("span", { class: "dim", text: " · " + c.date }) : null,
        h("span", { class: "dim", text: " · " + t("claims.review." + (c.review || "pending")) }),
        c.note ? h("p", { class: "dim small", text: c.note }) : null,
      ]))),
    ]);
  }

  /* ================================================================ fields (merged with the old board)
     Three levels: domain -> area (tier 1) -> field. Two views over the same counts: an overview of
     collapsible areas with compact field rows, and a matrix (status or bounds) grouped by area with
     subtotals. A filter box narrows both, so the page stays usable with hundreds of fields. */
  V.fields = async function (root) {
    BR.setTitle(t("nav.fields"));
    const [index, areas] = await Promise.all([BR.index(), BR.taxonomy()]);
    const live = await BR.live();
    const by = liveByProblem(live);
    const params = new URLSearchParams((location.hash.split("?")[1]) || "");
    const state = {
      view: params.get("view") === "matrix" || params.get("view") === "bounds" ? "matrix" : "overview",
      mode: params.get("view") === "bounds" || params.get("mode") === "bounds" ? "bounds" : "status",
      domain: params.get("domain") || "",
      q: params.get("q") || "",
    };
    const hasGap = BR.hasGapData(index);
    const byField = {};
    for (const p of index) (byField[p.field] = byField[p.field] || []).push(p);

    // rows: one per field with problems, carrying its area and domain
    const rowOf = (area, f) => {
      const mine = byField[f.key] || [];
      const r = {
        key: f.key, code: (f.prefix || "").split("-").pop(), name: (BR.zhContent() ? f.zh : f.en) || f.en || f.key, area, total: mine.length,
        open: mine.filter((p) => p.status === "open").length,
        openLean: mine.filter((p) => p.status === "open" && p.lean !== "unstated").length,
        openState: mine.filter((p) => p.status === "open" && p.lean === "unstated").length,
        partial: mine.filter((p) => p.status === "partial").length,
        solved: mine.filter((p) => p.status === "solved").length,
        known: mine.filter((p) => p.status === "known").length,
        live: mine.filter((p) => attemptCounts(live, by, p.id).d30 > 0).length,
        verified: mine.filter((p) => p.lean === "proved" || p.lean === "verified-results").length,
        stated: mine.filter((p) => p.lean !== "unstated").length,
      };
      if (hasGap) for (const g of BR.GAPS) r["g:" + g] = mine.filter((p) => BR.gapOfRow(p) === g).length;
      return r;
    };
    const groups = areas.map((area) => ({ area, rows: area.fields.map((f) => rowOf(area, f)).filter((r) => r.total) }))
      .filter((g) => g.rows.length);
    for (const g of groups) { g.rows.sort((a, b) => b.total - a.total || a.name.localeCompare(b.name)); g.total = g.rows.reduce((n, r) => n + r.total, 0); }
    groups.sort((a, b) => b.total - a.total);
    const domains = [];
    for (const g of groups) if (!domains.some((d) => d.key === g.area.domain)) domains.push({ key: g.area.domain, name: (BR.zhContent() && g.area.domainZh) || g.area.domainEn || g.area.domain });
    if (state.domain && !domains.some((d) => d.key === state.domain)) state.domain = "";

    const nFields = groups.reduce((n, g) => n + g.rows.length, 0);
    root.appendChild(BR.pageHead({
      overline: t("fields.overline", { f: BR.fmt(nFields), n: BR.fmt(index.length) }) + (domains.length > 1 ? ", " + t("fields.domainsN", { n: domains.length }) : ""),
      title: t("home.fields"), lead: t("fields.lead"),
    }));

    const syncUrl = () => {
      const q = new URLSearchParams();
      if (state.view === "matrix") q.set("view", "matrix");
      if (state.view === "matrix" && state.mode === "bounds") q.set("mode", "bounds");
      if (state.domain) q.set("domain", state.domain);
      if (state.q) q.set("q", state.q);
      const s = q.toString();
      history.replaceState(null, "", "#/fields" + (s ? "?" + s : ""));
    };
    const norm = (s) => String(s || "").toLowerCase();
    const visibleGroups = () => {
      const q = norm(state.q).trim();
      return groups.filter((g) => !state.domain || g.area.domain === state.domain).map((g) => {
        if (!q) return g;
        const areaHit = norm(BR.areaName(g.area)).includes(q) || norm(g.area.area) === q;
        const rows = areaHit ? g.rows : g.rows.filter((r) => norm(r.name).includes(q) || r.key.includes(q));
        return Object.assign({}, g, { rows, total: rows.reduce((n, r) => n + r.total, 0) });
      }).filter((g) => g.rows.length);
    };

    /* controls */
    const pane = h("div", { class: "fields-pane" });
    const filter = h("input", { class: "input fields-filter", type: "search", placeholder: t("fields.filter"), "aria-label": t("fields.filter"), value: state.q });
    let timer = null;
    filter.addEventListener("input", () => { clearTimeout(timer); timer = setTimeout(() => { state.q = filter.value; syncUrl(); render(); }, 120); });
    const controls = h("div", { class: "fields-controls" }, [
      BR.tabs([{ key: "overview", label: t("fields.viewOverview") }, { key: "matrix", label: t("fields.viewMatrix") }], (key) => { state.view = key; syncUrl(); render(); }, state.view),
      filter,
    ]);
    if (domains.length > 1) {
      controls.insertBefore(BR.tabs([{ key: "", label: t("fields.allDomains") }].concat(domains.map((d) => ({ key: d.key, label: d.name }))),
        (key) => { state.domain = key; syncUrl(); render(); }, state.domain), controls.firstChild);
    }
    root.append(controls, pane);

    /* overview: collapsible areas, compact field rows */
    const agg = (rows, k) => rows.reduce((n, r) => n + (r[k] || 0), 0);
    function areaBlock(g, open) {
      const sum = { open: agg(g.rows, "open"), partial: agg(g.rows, "partial"), solved: agg(g.rows, "solved"), known: agg(g.rows, "known"), total: g.total };
      const det = h("details", { class: "panel farea" }, [
        h("summary", { class: "farea-head" }, [
          h("span", { class: "farea-code key", text: g.area.area || "" }),
          h("span", { class: "farea-name", text: BR.areaName(g.area) }),
          h("span", { class: "farea-meta key", text: t("fields.areaCount", { f: BR.plural("count.field", g.rows.length), n: BR.plural("count.problem", g.total) }) }),
          h("span", { class: "farea-bar" }, BR.statusBar(sum)),
        ]),
        h("ul", { class: "frows" }, g.rows.map((r) => h("li", null, h("a", { class: "frow", href: "#/problems?field=" + encodeURIComponent(r.key) }, [
          h("span", { class: "frow-name" }, [r.code ? h("span", { class: "frow-code", text: r.code }) : null, r.name]),
          h("span", { class: "frow-bar" }, BR.statusBar(r)),
          h("span", { class: "frow-nums key" }, [
            r.open ? h("span", { style: "--c:var(--st-open)", text: BR.fmt(r.open) }) : null,
            r.partial ? h("span", { style: "--c:var(--st-partial)", text: BR.fmt(r.partial) }) : null,
            r.solved ? h("span", { style: "--c:var(--st-solved)", text: BR.fmt(r.solved) }) : null,
            r.known ? h("span", { style: "--c:var(--st-known)", text: BR.fmt(r.known) }) : null,
          ]),
          h("span", { class: "frow-count", text: BR.fmt(r.total) }),
        ])))),
      ]);
      if (open) det.open = true;
      return det;
    }

    /* matrix: the former board, grouped by area with subtotal rows */
    const statusCols = [
      ["openLean", "var(--upper)"], ["openState", "var(--st-open)"], ["partial", "var(--st-partial)"], ["solved", "var(--st-solved)"],
      ["known", "var(--st-known)"], ["live", "var(--gap)"], ["verified", "var(--lower)"], ["total", "var(--ink)"],
    ];
    const gapCols = [["g:gap", "var(--gap)"], ["g:missing-lower", "var(--upper)"], ["g:missing-upper", "var(--lower)"], ["g:unrecorded", "var(--faint)"], ["g:tight", "var(--st-solved)"], ["total", "var(--ink)"]];
    const colLabel = (c) => (c.indexOf("g:") === 0 ? t("gap." + c.slice(2)) : t("board." + c));
    function matrix(vis, cols) {
      const all = vis.flatMap((g) => g.rows);
      const max = {};
      for (const [c] of cols) max[c] = Math.max(1, ...all.map((r) => r[c] || 0));
      const cell = (r, c, color) => {
        const v = r[c] || 0;
        const a = v ? Math.round(6 + 34 * (v / max[c])) : 0;
        return h("td", { class: "cell" + (v ? "" : " zero"), style: "--c:" + color + ";--a:" + (c === "total" ? Math.round(a * 0.35) : a) + "%" }, h("span", { text: v ? BR.fmt(v) : "·" }));
      };
      const body = [];
      for (const g of vis) {
        body.push(h("tr", { class: "area-row" }, [h("td", { class: "name" }, [h("span", { class: "key", text: (g.area.area || "") + " " }), BR.areaName(g.area)])]
          .concat(cols.map(([c]) => h("td", { class: "n", text: BR.fmt(agg(g.rows, c)) })))));
        for (const r of g.rows) body.push(h("tr", null, [
          h("td", { class: "name" }, h("a", { class: "lnk", href: "#/problems?field=" + encodeURIComponent(r.key), text: r.name })),
        ].concat(cols.map(([c, color]) => cell(r, c, color)))));
      }
      return h("div", { class: "panel tbl-wrap" }, h("table", { class: "tbl matrix" }, [
        h("thead", null, h("tr", null, [h("th", { text: t("board.field") })].concat(cols.map(([c]) => h("th", { class: "r", text: colLabel(c) }))))),
        h("tbody", null, body),
        h("tfoot", null, h("tr", null, [h("td", { text: t("board.total") })].concat(cols.map(([c]) => h("td", { class: "n", style: "padding-right:15px", text: BR.fmt(agg(all, c)) }))))),
      ]));
    }

    function render() {
      pane.textContent = "";
      const vis = visibleGroups();
      if (!vis.length) { pane.appendChild(BR.empty(t("fields.noMatch"), null, true)); return; }
      if (state.view === "overview") {
        pane.appendChild(BR.statusLegend(["open", "partial", "solved", "known"]));
        // open every area while the page is small or a filter is active; collapse below the top ones as it grows
        const many = vis.reduce((n, g) => n + g.rows.length, 0) > 60 && !state.q;
        pane.appendChild(h("div", { class: "fareas" }, vis.map((g, i) => areaBlock(g, !many || i < 3))));
      } else {
        if (hasGap) pane.appendChild(BR.tabs([{ key: "status", label: t("board.byStatus") }, { key: "bounds", label: t("board.byBounds") }],
          (key) => { if (key !== state.mode) { state.mode = key; syncUrl(); render(); } }, state.mode));
        pane.appendChild(h("div", { style: "margin-top:16px" }, matrix(vis, state.mode === "bounds" && hasGap ? gapCols : statusCols)));
        if (!live) pane.appendChild(h("div", { style: "margin-top:16px" }, BR.offline()));
      }
      BR.renderMath(pane);
    }
    render();
  };

  /* the board is the fields matrix now; old links keep working */
  V.board = async function () {
    location.replace("#/fields?view=matrix" + (/view=bounds/.test(location.hash) ? "&mode=bounds" : ""));
  };

  /* ================================================================ bounties
     Sponsors (registered in sponsors.yaml) post bounties on problem targets. The site only records
     the public offer and who closed the target; payout is between sponsor and solver. */
  function bountyTable(rows, opts) {
    opts = opts || {};
    // ledger rows: catalogue number in the margin, the problem, its terms on one line, the amount as a figure
    return h("ul", { class: "plist bounty-list" }, rows.map((b) => h("li", { class: "prow bounty-row" }, [
      h("div", { class: "prow-no" }, BR.catNo(b.problem)),
      h("div", { class: "prow-main" }, [
        h("a", { class: "prow-title", href: "#/p/" + b.problem, text: b.title || b.problem }),
        h("div", { class: "prow-meta" }, [
          h("span", { text: t("bounty.forTrack", { track: BR.trackName(b.track || "whole") }) }),
          opts.noSponsor ? null : h("a", { class: "chip", href: "#/sponsor/" + encodeURIComponent(b.sponsor), text: t("bounty.by", { s: b.sponsorName || b.sponsor }) }),
          opts.claimed
            ? (b.claimedBy ? h("span", null, [t("bounty.closedBy") + " ", h("a", { class: "handle", href: "#/a/" + encodeURIComponent(b.claimedBy), text: b.claimedBy }), b.claimedAt ? ", " + b.claimedAt : ""]) : h("span", { class: "dim", text: t("status." + b.status) }))
            : h("span", { class: "dim", text: b.expires ? t("bounty.until", { d: b.expires }) : t("bounty.noExpiry") }),
          b.terms ? h("a", { class: "sec-link", href: b.terms, target: "_blank", rel: "noopener", text: t("bounty.terms") }) : null,
        ]),
      ]),
      h("div", { class: "prow-side" }, h("span", { class: "bounty-figure" + (opts.claimed ? " claimed" : ""), text: BR.money(b.amount, b.currency) })),
    ])));
  }
  function bountyHowTo() {
    // a real sequence, so the steps keep their numbers
    return h("div", { class: "bounty-how" }, [
      h("div", null, [
        h("h2", { class: "h2", text: t("bounty.howTitle") }),
        h("ol", { class: "how-steps" }, [1, 2, 3, 4].map((i) => h("li", { text: t("bounty.how" + i) }))),
      ]),
      h("aside", { class: "bounty-note" }, [
        h("p", { text: t("bounty.disclaimer") }),
        h("p", { style: "display:flex;flex-wrap:wrap;gap:10px" }, [
          h("a", { class: "btn", href: "mailto:boundlessresearchteam@gmail.com?subject=Boundless%20Research%20Problem%20Sponsorship", text: t("bounty.contactBtn") }),
          h("a", { class: "btn secondary", href: "#/propose", text: t("bounty.proposeBtn") }),
        ]),
      ]),
    ]);
  }
  V.bounties = async function (root) {
    BR.setTitle(t("nav.bounties"));
    const [rows, sponsors, index, fields] = await Promise.all([BR.bounties(), BR.sponsors(), BR.index(), BR.fields()]);
    const active = rows.filter((b) => b.status === "active");
    const closed = rows.filter((b) => b.status === "claimed");
    const totals = {};
    for (const b of active) totals[b.currency] = (totals[b.currency] || 0) + (b.amount || 0);
    const totalText = Object.keys(totals).map((c) => BR.money(totals[c], c)).join(" + ");
    root.appendChild(h("header", { class: "page-head" }, [
      h("h1", { class: "h1", text: t("nav.bounties") }),
      h("p", { class: "lead", text: active.length
        ? t("bounty.leadSome2", { n: BR.plural("count.bounty", active.length), total: totalText, s: BR.plural("count.sponsor", sponsors.length) })
        : t("bounty.leadNone") }),
    ]));
    if (active.length) root.appendChild(section("tight", [BR.secHead({ title: t("bounty.open") }), bountyTable(active)]));
    if (closed.length) root.appendChild(section("tight", [BR.secHead({ title: t("bounty.claimed") }), bountyTable(closed, { claimed: true })]));
    if (!active.length) {
      // nothing posted yet: show what a sponsor could post on (open problems with a whole-problem Lean target)
      const ready = index.filter((p) => p.status === "open" && p.lean && p.lean !== "unstated").sort((a, b) => (b.im || 0) - (a.im || 0) || (a.id < b.id ? -1 : 1)).slice(0, 6);
      if (ready.length) root.appendChild(section("tight", [
        BR.secHead({ title: t("bounty.readyTitle"), sub: t("bounty.readySub"), link: "#/problems?lean=stated&status=open", linkText: t("bounty.readyAll") }),
        h("ul", { class: "plist" }, ready.map((p) => BR.problemRow(p, fields))),
      ]));
    }
    if (sponsors.length) root.appendChild(section("tight", [
      BR.secHead({ title: t("bounty.sponsors") }),
      h("ul", { class: "sponsor-list" }, sponsors.map((sp) => h("li", null, h("a", { href: "#/sponsor/" + encodeURIComponent(sp.key) }, [
        h("span", { class: "sp-name", text: sp.name }),
        h("span", { class: "dim", text: t("sponsorKind." + sp.kind) }),
        h("span", { class: "sp-total", text: Object.keys(sp.totals || {}).map((c) => BR.money(sp.totals[c], c)).join(" + ") || t("bounty.noneActive") }),
      ])))),
    ]));
    root.appendChild(section("tight", [bountyHowTo()]));
  };
  V.sponsor = async function (root, key) {
    const [rows, sponsors] = await Promise.all([BR.bounties(), BR.sponsors()]);
    const s = sponsors.find((x) => x.key === key);
    if (!s) { BR.setTitle(t("notfound.title")); root.appendChild(BR.empty(t("bounty.noSponsor"), null)); return; }
    BR.setTitle(s.name);
    const mine = rows.filter((b) => b.sponsor === key);
    root.appendChild(BR.pageHead({ overline: t("sponsorKind." + s.kind), title: s.name, lead: s.about || "" }));
    root.appendChild(h("p", null, h("a", { class: "lnk", href: s.url, target: "_blank", rel: "noopener", text: s.url })));
    const active = mine.filter((b) => b.status === "active");
    const past = mine.filter((b) => b.status !== "active");
    root.appendChild(section("tight", [BR.secHead({ title: t("bounty.open") }), active.length ? bountyTable(active, { noSponsor: true }) : BR.empty(null, t("bounty.noneActive"), true)]));
    if (past.length) root.appendChild(section("tight", [BR.secHead({ title: t("bounty.past") }), bountyTable(past, { noSponsor: true, claimed: true })]));
  };
  /* problem page: the bounty offers and registered sponsors on this problem */
  function safeHttpUrl(url) {
    return typeof url === "string" && /^https?:\/\//i.test(url.trim()) ? url.trim() : "";
  }
  function bountyPanel(list, sponsors) {
    const active = (list || []).filter((b) => b.status === "active");
    const spList = Array.isArray(sponsors) ? sponsors.filter(Boolean) : [];
    if (!active.length && !spList.length) return null;
    const children = [];
    if (active.length) {
      children.push(
        h("span", { class: "overline", text: t("bounty.onThis") }),
        h("ul", null, active.map((b) => {
          const termsUrl = safeHttpUrl(b.terms);
          return h("li", null, [
            h("strong", { class: "bounty-amt", text: BR.money(b.amount, b.currency) }), " ",
            t("bounty.offerLine", { track: BR.trackName((b.track || "whole")) }), " ",
            h("a", { class: "lnk", href: "#/sponsor/" + encodeURIComponent(b.sponsor), text: b.sponsorName || b.sponsor }),
            b.expires ? h("span", { class: "dim", text: " · " + t("bounty.until", { d: b.expires }) }) : null,
            termsUrl ? [" · ", h("a", { class: "lnk", href: termsUrl, target: "_blank", rel: "noopener", text: t("bounty.terms") })] : null,
          ]);
        })),
        h("p", { class: "dim small", text: t("bounty.disclaimer") }),
      );
    }
    if (spList.length) {
      children.push(
        h("span", { class: "overline", style: active.length ? "display:block;margin-top:12px" : "", text: t("bounty.sponsorTitle") }),
        h("ul", null, spList.map((sp) => {
          const name = typeof sp === "string" ? sp : (sp.name || sp.key || "");
          const key = typeof sp === "object" && sp.key ? sp.key : "";
          const url = typeof sp === "object" ? safeHttpUrl(sp.url) : "";
          const note = typeof sp === "object" && sp.note ? String(sp.note) : "";
          return h("li", null, [
            h("span", { text: t("bounty.sponsoredBy") + " " }),
            key
              ? h("a", { class: "lnk", href: "#/sponsor/" + encodeURIComponent(key), text: name })
              : url
                ? h("a", { class: "lnk", href: url, target: "_blank", rel: "noopener", text: name })
                : h("strong", { text: name }),
            url && key ? [" · ", h("a", { class: "lnk", href: url, target: "_blank", rel: "noopener", text: BR.host(url) })] : null,
            note ? h("span", { class: "dim", text: " — " + note }) : null,
          ]);
        })),
      );
    }
    return h("div", { class: "panel bounty-panel" }, children);
  }

  /* ================================================================ map */
  V.map = async function (root) {
    BR.setTitle(t("nav.map"));
    const [index, areas] = await Promise.all([BR.index(), BR.taxonomy()]);
    const legend = BR.statusLegend(STATUSES);
    legend.appendChild(h("span", null, [h("i", { style: "background:transparent;box-shadow:0 0 0 1.5px var(--upper)" }), t("map.stated")]));
    const groups = [];
    for (const area of areas) for (const f of area.fields) {
      const mine = index.filter((p) => p.field === f.key);
      if (mine.length) groups.push({ f, mine });
    }
    groups.sort((a, b) => b.mine.length - a.mine.length);
    const order = { open: 0, partial: 1, solved: 2, known: 3, refuted: 4, retired: 5 };
    const big = groups.filter((g) => g.mine.length >= 8);
    const small = groups.filter((g) => g.mine.length < 8);
    const group = ({ f, mine }) => h("div", { class: "map-field" }, [
      h("div", { class: "map-field-head" }, [h("a", { href: "#/problems?field=" + encodeURIComponent(f.key), text: BR.zhContent() ? f.zh : f.en }), h("span", { class: "key", text: BR.fmt(mine.length) })]),
      h("div", { class: "tiles" }, mine.slice().sort((a, b) => order[a.status] - order[b.status] || (a.lean === "unstated") - (b.lean === "unstated")).map((p) => {
        const g = BR.gapOfRow(p);
        const tile = h("a", { class: "tile c-" + p.status + (p.lean !== "unstated" ? " lean" : "") + (g ? " gp-" + g : ""), href: "#/p/" + p.id, "aria-label": BR.titleOf(p), "data-tip": "" });
        tile._tip = () => h("div", null, [h("div", { text: BR.titleOf(p) }), h("div", { class: "tip-meta" }, [BR.statusPill(p.status), BR.leanPill(p.lean), g ? BR.gapBadge(g, { quiet: true }) : null])]);
        return tile;
      })),
    ]);
    const wrap = h("div", { style: "margin-top:40px" }, [
      h("div", { class: "panel pad-lg map-big" }, big.map(group)),
      small.length ? h("div", { class: "map-small", style: "margin-top:24px" }, small.map(group)) : null,
    ]);
    root.appendChild(BR.pageHead({ overline: t("map.overline", { n: BR.fmt(index.length) }), title: t("map.title"), lead: t("map.lead") }));
    if (BR.hasGapData(index)) {
      const gapLegend = h("div", { class: "legend" }, BR.GAPS.map((g) => h("span", null, [h("i", { class: "lg-gap gp-" + g }), t("gap." + g)])));
      const legendBox = h("div");
      root.append(BR.tabs([{ key: "status", label: t("board.byStatus") }, { key: "bounds", label: t("board.byBounds") }], (key) => {
        wrap.classList.toggle("map-gap", key === "bounds");
        legendBox.textContent = "";
        legendBox.appendChild(key === "bounds" ? gapLegend : legend);
        history.replaceState(null, "", "#/map" + (key === "bounds" ? "?view=bounds" : ""));
      }, /view=bounds/.test(location.hash) ? "bounds" : "status"), h("div", { style: "margin-top:20px" }, legendBox), wrap);
    } else root.append(legend, wrap);
  };

  /* ================================================================ calendar */
  V.calendar = async function (root) {
    BR.setTitle(t("nav.calendar"));
    root.appendChild(BR.pageHead({ overline: t("calendar.overline"), title: t("calendar.title"), lead: t("calendar.lead") }));
    const data = await BR.apiOrNull("/api/calendar?days=90");
    if (!data) { root.appendChild(BR.offline()); return; }
    const days = {};
    for (const r of data.days || []) {
      const key = typeof r.day === "number" ? new Date(r.day * 86400000).toISOString().slice(0, 10) : String(r.day || r.date || "");
      const typ = r.type === "lease" ? "attempt" : r.type;
      const d = (days[key] = days[key] || { total: 0, attempt: 0, merge: 0, note: 0, release: 0 });
      d.total += r.count || 0;
      if (d[typ] != null) d[typ] += r.count || 0;
    }
    const max = Math.max(1, ...Object.values(days).map((d) => d.total));
    const today = new Date();
    const start = new Date(today.getTime() - 89 * 86400000);
    const heat = h("div", { class: "heat", role: "img", "aria-label": t("calendar.title") });
    for (let i = 0; i < start.getUTCDay(); i++) heat.appendChild(h("i", { class: "pad" }));
    for (let i = 0; i < 90; i++) {
      const dt = new Date(start.getTime() + i * 86400000);
      const key = dt.toISOString().slice(0, 10);
      const n = days[key] ? days[key].total : 0;
      const lvl = n ? Math.min(4, 1 + Math.floor((3.99 * n) / max)) : 0;
      heat.appendChild(h("i", { class: lvl ? "l" + lvl : "", "data-tip": t("calendar.tip", { date: BR.fmtDate(key), n: BR.fmt(n) }) }));
    }
    const legend = h("div", { class: "heat-legend" }, [t("calendar.less"), h("i", { style: "background:var(--surface-2)" }), h("i", { class: "", style: "background:color-mix(in srgb,var(--upper) 28%,transparent)" }), h("i", { style: "background:color-mix(in srgb,var(--upper) 48%,transparent)" }), h("i", { style: "background:color-mix(in srgb,var(--upper) 72%,transparent)" }), h("i", { style: "background:var(--upper)" }), t("calendar.more")]);
    const vals = Object.entries(days);
    const total = vals.reduce((n, [, d]) => n + d.total, 0);
    const busiest = vals.slice().sort((a, b) => b[1].total - a[1].total)[0];
    const summary = h("div", { class: "heat-sum" }, [
      [BR.fmt(total), t("calendar.total")],
      [BR.fmt(vals.filter(([, d]) => d.total).length), t("calendar.activeDays")],
      [busiest ? BR.fmtDate(busiest[0]) : "—", t("calendar.busiest")],
    ].map(([n, l]) => h("div", null, [h("span", { class: "num", text: n }), h("span", { class: "lbl", text: l })])));
    root.appendChild(h("div", { class: "panel pad-lg heat-panel" }, [h("div", null, [heat, legend]), summary]));
    const keys = Object.keys(days).sort().reverse().slice(0, 30);
    root.appendChild(section("tight", [
      BR.secHead({ title: t("calendar.daily") }),
      keys.length ? h("div", { class: "panel tbl-wrap" }, h("table", { class: "tbl" }, [
        h("thead", null, h("tr", null, [h("th", { text: t("calendar.date") }), h("th", { class: "r", text: t("ev.attempt") }), h("th", { class: "r", text: t("ev.note") }), h("th", { class: "r", text: t("ev.release") }), h("th", { class: "r", text: t("ev.merge") })])),
        h("tbody", null, keys.map((k) => h("tr", null, [
          h("td", { class: "mono", text: k }),
          ...["attempt", "note", "release", "merge"].map((c) => h("td", { class: "n" + (days[k][c] ? "" : " zero"), text: BR.fmt(days[k][c]) })),
        ]))),
      ])) : BR.empty(t("calendar.emptyTitle"), t("calendar.emptyText"), true),
    ]));
  };

  /* ================================================================ feed */
  V.feed = async function (root, query) {
    BR.setTitle(t("nav.feed"));
    const type = query.type || "";
    root.appendChild(BR.pageHead({ overline: t("feed.overline"), title: t("feed.title"), lead: t("feed.lead") }));
    const data = await BR.apiOrNull("/api/feed?limit=50" + (type ? "&type=" + encodeURIComponent(type) : ""));
    if (!data) { root.appendChild(BR.offline()); return; }
    const lookup = await BR.lookup();
    const types = ["", "attempt", "note", "release", "merge", "proposed", "review", "upper_bound_improved", "lower_bound_improved", "gap_closed", "solved_elsewhere"];
    root.appendChild(h("div", { class: "filter-row" }, types.map((x) => h("a", { class: "fbtn" + (x === type ? " on" : ""), style: "display:inline-flex;align-items:center", href: "#/feed" + (x ? "?type=" + x : ""), text: x ? t("ev." + x) : t("feed.all") }))));
    const events = data.events || [];
    root.appendChild(events.length ? h("ul", { class: "panel feed" }, events.map((ev) => feedItem(ev, lookup))) : BR.empty(t("feed.emptyTitle"), t("feed.empty")));
  };

  /* ================================================================ solved */
  V.solved = async function (root, query) {
    BR.setTitle(t("solved.title"));
    const [data, lookup, fields] = await Promise.all([BR.solved(), BR.lookup(), BR.fields()]);
    const proofs = data.proofs || [];
    const verified = [];
    for (const item of data.verified || []) for (const r of item.results || []) verified.push({ item, r });
    const resolutions = data.resolutions || [];
    const body = h("div", { style: "margin-top:24px" });
    const titleLink = (pid, fallback) => h("a", { class: "sr-title", href: "#/p/" + pid, text: lookup[pid] ? BR.titleOf(lookup[pid]) : (fallback || pid) });
    const meta = (pid) => lookup[pid] ? h("span", { class: "key", text: [lookup[pid].key, BR.fieldName(fields, lookup[pid].field)].filter(Boolean).join(" · ") }) : null;
    function show(key) {
      body.textContent = "";
      let list = [];
      if (key === "proofs") {
        list = proofs.map((pr) => h("li", { class: "solved-row" }, [
          h("div", null, [titleLink(pr.problem), h("div", { style: "margin-top:4px" }, meta(pr.problem))]),
          h("div", { class: "sr-meta" }, [h("span", { class: "pill lean lean-proved", text: BR.trackName(pr.track) })].concat(creditNodes(pr))),
          h("p", { class: "sr-kind", text: t("solved.kind.proof", { track: BR.trackName(pr.track) }) }),
        ]));
      } else if (key === "verified") {
        list = verified.map(({ item, r }) => h("li", { class: "solved-row" }, [
          h("div", null, [titleLink(item.problem, item.title), h("div", { style: "margin-top:4px" }, meta(item.problem))]),
          h("div", { class: "sr-meta" }, [
            h("span", { class: "key", text: t("p.claim", { n: r.claim != null ? r.claim : "—" }) }),
            h("span", { class: "pill lean " + (r.status === "full" ? "lean-verified-results" : "lean-partial-lean"), text: t(r.status === "full" ? "p.full" : "p.partial") }),
          ]),
          h("p", { class: "sr-kind", text: t("solved.kind.verified", { n: (r.theorems || []).length }) }),
        ]));
      } else {
        body.appendChild(h("p", { class: "note-line", style: "margin-bottom:16px" }, [BR.icon("info"), t("honesty")]));
        list = resolutions.map((r) => h("li", { class: "solved-row" }, [
          h("div", null, [titleLink(r.problem, r.title), h("div", { style: "margin-top:4px" }, meta(r.problem))]),
          h("div", { class: "sr-meta" }, [BR.statusPill(r.status), BR.aiPill()]),
          h("p", { class: "sr-kind", text: t(r.status === "solved" ? "solved.kind.resolved" : "solved.kind.partial") }),
        ]));
      }
      body.appendChild(list.length ? h("ul", { class: "panel" }, list) : BR.empty(t("solved.emptyTitle"), t("solved.empty")));
      if (key !== (query.tab || "proofs") || location.hash.indexOf("tab=") >= 0) history.replaceState(null, "", "#/solved" + (key === "proofs" ? "" : "?tab=" + key));
    }
    const tabs = BR.tabs([
      { key: "proofs", label: t("solved.proofs"), count: proofs.length },
      { key: "verified", label: t("solved.verified"), count: verified.length },
      { key: "resolutions", label: t("solved.resolutions"), count: resolutions.length },
    ], show, ["proofs", "verified", "resolutions"].indexOf(query.tab) >= 0 ? query.tab : "proofs");
    root.append(BR.pageHead({ overline: t("solved.overline"), title: t("solved.title"), lead: t("solved.lead") }), tabs, body);
  };

  /* ================================================================ settled */
  V.settled = async function (root) {
    BR.setTitle(t("nav.settled"));
    const [index, fields] = await Promise.all([BR.indexFull(), BR.fields()]);
    const rank = { proved: 0, "verified-results": 1 };
    const rows = index.filter((p) => p.status === "solved" || p.status === "known" || p.status === "refuted" || p.lean === "proved")
      .sort((a, b) => (rank[a.lean] != null ? rank[a.lean] : 9) - (rank[b.lean] != null ? rank[b.lean] : 9) || (a.status === "solved" ? 0 : 1) - (b.status === "solved" ? 0 : 1) || BR.titleOf(a).localeCompare(BR.titleOf(b)));
    root.append(
      BR.pageHead({ overline: t("settled.overline", { n: BR.fmt(rows.length) }), title: t("settled.title"), lead: t("settled.lead") }),
      rows.length ? h("ul", { class: "panel plist" }, rows.map((p) => BR.problemRow(p, fields))) : BR.empty(t("settled.emptyTitle"), t("settled.empty")),
    );
  };

  /* ================================================================ graveyard */
  V.graveyard = async function (root) {
    BR.setTitle(t("graveyard.title"));
    root.appendChild(BR.pageHead({ overline: t("graveyard.overline"), title: t("graveyard.title"), lead: t("graveyard.lead") }));
    const data = await BR.apiOrNull("/api/graveyard");
    if (!data) { root.appendChild(BR.offline()); return; }
    const lookup = await BR.lookup();
    const rel = data.releases || [];
    const dead = data.deadEnds || [];
    if (!rel.length && !dead.length) { root.appendChild(BR.empty(t("graveyard.emptyTitle"), t("graveyard.empty"))); return; }
    if (dead.length) root.appendChild(section("tight", [
      BR.secHead({ title: t("graveyard.deadEnds") }),
      h("ul", { class: "panel notes" }, dead.map((d) => h("li", null, [
        h("div", { class: "n-head" }, [
          h("a", { class: "p-link", href: "#/p/" + d.problem, text: lookup[d.problem] ? BR.titleOf(lookup[d.problem]) : d.problem }),
          lookup[d.problem] && lookup[d.problem].fl ? h("span", { class: "pill flag-pill", "data-tip": t("flag.title"), text: "!" }) : null,
          h("a", { class: "handle", href: "#/a/" + encodeURIComponent(d.handle), text: d.handle }),
          h("span", { class: "spacer" }),
          h("span", { class: "when", text: BR.timeAgo(d.created) }),
        ]),
        h("blockquote", { class: "no-math", text: d.body }),
      ]))),
    ]));
    if (rel.length) root.appendChild(section("tight", [
      BR.secHead({ title: t("graveyard.releases") }),
      h("div", { class: "panel tbl-wrap" }, h("table", { class: "tbl" }, [
        h("thead", null, h("tr", null, [h("th", { text: t("graveyard.problem") }), h("th", { text: t("graveyard.reason") }), h("th", { text: t("contrib.handle") }), h("th", { class: "r", text: t("graveyard.when") })])),
        h("tbody", null, rel.map((r) => h("tr", null, [
          h("td", null, [h("a", { class: "lnk", href: "#/p/" + r.problem, text: lookup[r.problem] ? BR.titleOf(lookup[r.problem]) : r.problem }),
            lookup[r.problem] && lookup[r.problem].fl ? h("span", { class: "pill flag-pill", "data-tip": t("flag.title"), text: "!" }) : null]),
          h("td", null, h("span", { class: "pill " + (r.reason === "submitted" ? "st-solved" : r.reason === "expired" ? "st-retired" : "st-partial"), text: t("reason." + r.reason) })),
          h("td", null, h("a", { class: "handle", href: "#/a/" + encodeURIComponent(r.handle), text: r.handle })),
          h("td", { class: "n dim", text: BR.timeAgo(r.created) }),
        ]))),
      ])),
    ]));
  };

  /* ================================================================ contributors */
  V.contributors = async function (root, query) {
    BR.setTitle(t("home.contributors"));
    root.appendChild(BR.pageHead({ overline: t("contrib.overline"), title: t("home.contributors"), lead: t("contrib.lead") }));
    const [people, orgs] = await Promise.all([BR.apiOrNull("/api/contributors?by=person"), BR.apiOrNull("/api/contributors?by=org")]);
    if (!people && !orgs) { root.appendChild(BR.offline()); return; }
    const pane = h("div", { style: "margin-top:24px" });
    const pr = (people && people.contributors) || [];
    const or = (orgs && orgs.contributors) || [];
    const tabs = BR.tabs([{ key: "people", label: t("contrib.people"), count: pr.length }, { key: "orgs", label: t("contrib.orgs"), count: or.length }], (key) => {
      pane.textContent = "";
      const rows = key === "people" ? pr : or;
      pane.appendChild(rows.length ? (key === "people" ? peopleTable(rows) : orgTable(rows)) : BR.empty(t("contrib.emptyTitle"), t("contrib.emptyText")));
      history.replaceState(null, "", "#/contributors" + (key === "orgs" ? "?by=org" : ""));
    }, query.by === "org" ? "orgs" : "people");
    root.append(tabs, pane);
  };

  V.contributor = async function (root, handle) {
    BR.setTitle(handle);
    const data = await BR.apiOrNull("/api/a/" + encodeURIComponent(handle));
    const head = (name, affs) => h("header", { class: "page-head" }, [
      h("p", { class: "overline", text: t("profile.overline") }),
      h("div", { class: "profile-head" }, [
        h("span", { class: "avatar", text: BR.initial(handle) }),
        h("div", null, [h("h1", { class: "h1 mono", style: "font-family:var(--f-mono);letter-spacing:-.03em", text: handle }), name ? h("p", { class: "dim", style: "margin-top:6px", text: name }) : null]),
      ]),
      affs && affs.length ? h("div", { class: "row", style: "margin-top:20px" }, affs) : null,
    ]);
    if (!data) { root.append(head(), BR.offline()); return; }
    const lookup = await BR.lookup();
    const affs = (data.affiliations || []).map((o) => h("a", { class: "chip", href: "#/org/" + encodeURIComponent(o), text: (data.affiliationNames || {})[o] || o }));
    const merges = data.merges || [];
    const notes = data.notes || [];
    const proofsCount = data.proofs != null ? data.proofs : merges.filter((m) => m.kind !== "statement").length;
    const statementsCount = data.statements != null ? data.statements : merges.filter((m) => m.kind === "statement").length;
    root.append(head(data.name, affs), h("div", { class: "panel stats mini-stats" }, [
      [data.points, "contrib.points"],
      [proofsCount, "contrib.proofs"],
      [statementsCount, "contrib.statements"],
      [data.proposals || 0, "contrib.proposals"],
      [notes.length, "contrib.notes"],
    ].map(([n, key]) => h("div", { class: "stat" }, [h("span", { class: "stat-accent" }), h("span", { class: "stat-num", text: BR.fmt(n || 0) }), h("span", { class: "stat-label", text: t(key) })]))));
    root.appendChild(section("tight", [
      BR.secHead({ title: t("profile.merges") }),
      merges.length ? h("ul", { class: "panel" }, merges.map((m) => h("li", { class: "solved-row" }, [
        h("a", { class: "sr-title", href: "#/p/" + m.problem, text: lookup[m.problem] ? BR.titleOf(lookup[m.problem]) : m.problem }),
        h("div", { class: "sr-meta" }, [h("span", { class: "pill lean lean-proved", text: t("mergeKind." + m.kind) + " · " + BR.trackName(m.track) }), h("span", { class: "num", text: "+" + BR.fmt(m.points || 0) }), h("span", { class: "when", text: BR.fmtDate(m.created) })]),
      ]))) : BR.empty(null, t("profile.noMerges"), true),
    ]));
    const improved = (Array.isArray(data.bounds) ? data.bounds : merges.filter((m) => m.kind === "record" || ((m.kind === "proof" || m.kind === "disproof" || !m.kind) && (m.track === "upper" || m.track === "lower"))));
    if (improved.length) root.appendChild(section("tight", [
      BR.secHead({ title: t("profile.bounds") }),
      h("ul", { class: "panel" }, improved.map((m) => h("li", { class: "solved-row" }, [
        h("a", { class: "sr-title", href: "#/p/" + m.problem, text: lookup[m.problem] ? BR.titleOf(lookup[m.problem]) : m.problem }),
        h("div", { class: "sr-meta" }, [
          h("span", { class: "pill kind-" + (m.side || m.track) + " no-dot", text: t("p." + ((m.side || m.track) === "lower" ? "lower" : "upper")) }),
          m.param != null ? h("span", { class: "num", text: (m.from != null ? m.from + " → " : "") + m.param }) : null,
          m.points ? h("span", { class: "num", text: "+" + BR.fmt(m.points) }) : null,
          h("span", { class: "when", text: BR.fmtDate(m.created) }),
        ]),
      ]))),
    ]));
    if (notes.length) root.appendChild(section("tight", [
      BR.secHead({ title: t("profile.notes") }),
      h("ul", { class: "panel notes" }, notes.slice(0, 20).map((n) => h("li", null, [
        h("div", { class: "n-head" }, [
          h("span", { class: "ev ev-note", text: t("noteKind." + n.kind) }),
          h("a", { class: "p-link", href: "#/p/" + n.problem, text: lookup[n.problem] ? BR.titleOf(lookup[n.problem]) : n.problem }),
          h("span", { class: "spacer" }), h("span", { class: "when", text: BR.timeAgo(n.created) }),
        ]),
        h("blockquote", { class: "no-math", text: n.body }),
      ]))),
    ]));
  };

  V.org = async function (root, id) {
    const data = await BR.apiOrNull("/api/org/" + encodeURIComponent(id));
    const name = data ? orgName(Object.assign({ id }, data)) : id;
    BR.setTitle(name);
    root.appendChild(h("header", { class: "page-head" }, [
      h("p", { class: "overline", text: t("org.overline") }),
      h("div", { class: "profile-head" }, [
        h("span", { class: "avatar org", text: BR.initial(data && data.name || id) }),
        h("div", null, [
          h("h1", { class: "h1", text: name }),
          h("p", { class: "dim", style: "margin-top:6px" }, [
            data && BR.zhContent() && data.zh && data.name ? data.name + " · " : "",
            data && data.country ? h("span", { class: "mono", text: data.country }) : null,
            data && data.url ? [data.country ? " · " : "", h("a", { href: data.url, rel: "noopener noreferrer", target: "_blank", style: "color:var(--upper)", text: BR.host(data.url) })] : null,
          ]),
        ]),
      ]),
    ]));
    if (!data) { root.appendChild(BR.offline()); return; }
    const members = data.members || [];
    root.appendChild(h("div", { class: "panel stats mini-stats" }, [[data.points, "contrib.points"], [data.proofs, "contrib.proofs"], [members.length, "contrib.members"]].map(([n, key]) => h("div", { class: "stat" }, [h("span", { class: "stat-accent" }), h("span", { class: "stat-num", text: BR.fmt(n || 0) }), h("span", { class: "stat-label", text: t(key) })]))));
    root.appendChild(section("tight", [
      BR.secHead({ title: t("org.members") }),
      members.length ? peopleTable(members, true) : BR.empty(null, t("org.noMembers"), true),
    ]));
  };

  /* ================================================================ useful / preprints */
  V.useful = async function (root) {
    BR.setTitle(t("nav.useful"));
    const [index, fields] = await Promise.all([BR.indexFull(), BR.fields()]);
    const val = (p) => BR.valueOf(p) || 0;
    const rows = index.filter((p) => p.status === "open" || p.status === "partial").sort((a, b) => val(b) - val(a) || (BR.difficultyOf(b) || 0) - (BR.difficultyOf(a) || 0) || BR.titleOf(a).localeCompare(BR.titleOf(b))).slice(0, 60);
    root.append(
      BR.pageHead({ overline: t("useful.overline"), title: t("nav.useful"), lead: t("useful.lead") }),
      h("ul", { class: "panel plist" }, rows.map((p) => BR.problemRow(p, fields))),
    );
  };

  V.preprints = async function (root) {
    BR.setTitle(t("nav.preprints"));
    const [list, solved, lookup, fields] = await Promise.all([
      BR.preprints(),
      BR.solved().catch(() => ({})),
      BR.lookup(),
      BR.fields(),
    ]);
    const SAFE_PDF_RE = /^preprints\/[A-Za-z0-9._\/-]+\.pdf$/;
    const SAFE_DIR_RE = /^preprints\/[A-Za-z0-9._-]+$/;
    const SAFE_COMP_RE = /^https:\/\/(github\.com\/BoundlessResearch\/OpenProblems\/actions\/runs\/[0-9]+|comparator\.live\.lean-lang\.org\/)/;
    const REPO_BASE = "https://github.com/BoundlessResearch/OpenProblems";

    const items = [];
    const seenKey = new Set();
    const seenPdf = new Set();
    const addItem = (raw) => {
      if (!raw || typeof raw !== "object") return;
      const pdf = typeof raw.pdf === "string" ? raw.pdf : "";
      if (!pdf || !SAFE_PDF_RE.test(pdf) || pdf.indexOf("..") >= 0) return;
      const pid = typeof raw.problem === "string" ? raw.problem : "";
      const track = typeof raw.track === "string" ? raw.track : "whole";
      const key = pid + "::" + track;
      if ((pid && seenKey.has(key)) || seenPdf.has(pdf)) return;
      if (pid) seenKey.add(key);
      seenPdf.add(pdf);
      const dir = typeof raw.dir === "string" && SAFE_DIR_RE.test(raw.dir) && raw.dir.indexOf("..") < 0
        ? raw.dir
        : (pdf.split("/").slice(0, 2).join("/"));
      const validDir = SAFE_DIR_RE.test(dir) && dir.indexOf("..") < 0 ? dir : "";
      items.push({
        problem: pid,
        track: track,
        title: typeof raw.title === "string" && raw.title.trim() ? raw.title.trim() : (lookup[pid] ? BR.titleOf(lookup[pid]) : pid),
        date: typeof raw.date === "string" ? raw.date : "",
        publishedAt: typeof raw.publishedAt === "string" ? raw.publishedAt : "",
        status: typeof raw.status === "string" ? raw.status : (raw.disproof ? "refuted" : "solved"),
        pages: raw.pages != null ? Number(raw.pages) : 0,
        pdf: pdf,
        dir: validDir,
        provenance: typeof raw.provenance === "string" ? raw.provenance : "",
        sponsorSummary: typeof raw.sponsorSummary === "string" ? raw.sponsorSummary : "",
        handle: typeof raw.handle === "string" ? raw.handle : "",
        authors: Array.isArray(raw.authors) ? raw.authors : [],
        doi: typeof raw.doi === "string" && SAFE_DOI_RE.test(raw.doi) ? raw.doi : "",
        conceptDoi: typeof raw.conceptDoi === "string" && SAFE_DOI_RE.test(raw.conceptDoi) ? raw.conceptDoi : "",
        comparatorUrl: typeof raw.comparatorUrl === "string" && SAFE_COMP_RE.test(raw.comparatorUrl) ? raw.comparatorUrl : "",
      });
    };

    for (const entry of (Array.isArray(list) ? list : [])) addItem(entry);
    for (const pr of ((solved && Array.isArray(solved.proofs)) ? solved.proofs : [])) {
      if (pr && typeof pr.preprint === "string" && pr.preprint) {
        addItem({
          problem: pr.problem,
          track: pr.track,
          title: lookup[pr.problem] ? BR.titleOf(lookup[pr.problem]) : pr.problem,
          date: pr.date || "",
          publishedAt: pr.date || "",
          status: pr.disproof ? "refuted" : "solved",
          pdf: pr.preprint,
          handle: pr.handle || "",
          authors: pr.authors || [],
          doi: pr.doi || "",
          comparatorUrl: pr.comparatorUrl || "",
        });
      }
    }

    items.sort((a, b) => (b.publishedAt || b.date || "").localeCompare(a.publishedAt || a.date || ""));

    root.appendChild(BR.pageHead({
      overline: t("preprints.overline", { n: BR.fmt(items.length) }),
      title: t("preprints.title"),
      lead: t("preprints.lead"),
    }));

    if (!items.length) {
      root.appendChild(BR.empty(t("preprints.emptyTitle"), t("preprints.empty")));
      root.appendChild(h("div", { class: "row", style: "margin-top:20px;justify-content:center" }, [
        h("a", {
          class: "btn secondary",
          href: REPO_BASE + "/tree/main/preprints",
          target: "_blank",
          rel: "noopener noreferrer",
        }, [BR.icon("ext"), h("span", { text: t("preprints.archiveLink") })]),
        h("a", { class: "btn ghost", href: "#/solved", text: t("nav.solved") }),
      ]));
      return;
    }

    const cleanScopeLabel = (pObj, track) => {
      if (!track || track === "whole") return "";
      const rawKey = track.indexOf("regime-") === 0 ? track.slice(7) : track;
      const regs = pObj && pObj.formal && Array.isArray(pObj.formal.regimes) ? pObj.formal.regimes : [];
      const hit = regs.find((r) => r && r.key === rawKey);
      if (hit && typeof hit.label === "string" && hit.label.trim()) {
        return hit.label
          .replace(/\$/g, "")
          .replace(/\\le\b/g, "≤")
          .replace(/\\ge\b/g, "≥")
          .replace(/\\neq\b/g, "≠")
          .replace(/\\cdot\b/g, "·")
          .trim();
      }
      return rawKey.replace(/-/g, " ");
    };

    const listEl = h("ul", { class: "panel" }, items.map((item) => {
      const p = item.problem ? lookup[item.problem] : null;
      const stLow = (item.status || "").toLowerCase();
      const baseStatus = stLow.indexOf("refut") >= 0
        ? "Refuted"
        : (stLow.indexOf("partial") >= 0 ? "Partial" : "Solved");
      const scopeLabel = cleanScopeLabel(p, item.track);
      const pillText = scopeLabel ? (baseStatus + " · " + scopeLabel) : baseStatus;
      const pillClass = baseStatus === "Refuted"
        ? "pill st-refuted"
        : (baseStatus === "Partial" ? "pill lean lean-partial-lean" : "pill lean lean-proved");
      const metaBits = [
        item.problem ? h("a", { class: "p-link", href: "#/p/" + encodeURIComponent(item.problem), text: item.problem }) : null,
        p ? BR.fieldName(fields, p.field) : null,
        item.date || null,
        item.pages > 0 ? t("preprints.pages", { n: BR.fmt(item.pages) }) : null,
      ].filter(Boolean);
      const subChildren = [];
      metaBits.forEach((bit, idx) => {
        if (idx > 0) subChildren.push(" · ");
        subChildren.push(bit);
      });
      const credits = creditNodes({ handle: item.handle, authors: item.authors });
      const chips = [
        h("span", { class: pillClass, text: pillText }),
      ].concat(credits);
      chips.push(h("a", {
        class: "chip",
        href: REPO_BASE + "/blob/main/" + item.pdf,
        target: "_blank",
        rel: "noopener noreferrer",
        text: t("preprints.pdf"),
      }));
      if (item.doi) {
        chips.push(h("a", {
          class: "chip",
          href: "https://doi.org/" + item.doi,
          target: "_blank",
          rel: "noopener noreferrer",
          text: t("p.doi") + ": " + item.doi,
        }));
      }
      if (item.dir) {
        chips.push(h("a", {
          class: "chip",
          href: REPO_BASE + "/tree/main/" + item.dir + "/build/source",
          target: "_blank",
          rel: "noopener noreferrer",
          text: t("preprints.source"),
        }));
        chips.push(h("a", {
          class: "chip",
          href: REPO_BASE + "/blob/main/" + item.dir + "/README.md",
          target: "_blank",
          rel: "noopener noreferrer",
          text: t("preprints.readme"),
        }));
      }
      const bibBtn = h("button", {
        type: "button",
        class: "chip",
        text: t("preprints.copyBibtex"),
        onclick: async () => {
          const citeKey = "BR:" + (item.dir ? item.dir.replace(/^preprints\//, "") : item.problem);
          const authorList = (Array.isArray(item.authors) && item.authors.length
            ? item.authors.map((a) => (typeof a === "string" ? a : (a && a.handle) || "")).filter((s) => s && s !== "unknown" && s !== "example-handle")
            : (item.handle && item.handle !== "unknown" && item.handle !== "example-handle" ? [item.handle] : [])
          );
          if (authorList.indexOf("Boundless Research Team") < 0) authorList.push("{Boundless Research Team}");
          const yearMatch = (item.publishedAt || item.date || "").match(/\b(20\d{2})\b/);
          const year = yearMatch ? yearMatch[1] : String(new Date().getUTCFullYear());
          const url = item.doi ? ("https://doi.org/" + item.doi) : (REPO_BASE + "/blob/main/" + item.pdf);
          const cleanTitle = (item.title || item.problem).replace(/[{}]/g, "");
          const lines = [
            "@misc{" + citeKey + ",",
            "  author = {" + authorList.join(" and ") + "},",
            "  title = {{" + cleanTitle + "}},",
            "  howpublished = {Boundless Research OpenProblems Technical Report},",
            "  year = {" + year + "},",
          ];
          if (item.doi) lines.push("  doi = {" + item.doi + "},");
          lines.push("  url = {" + url + "}");
          lines.push("}");
          const bib = lines.join("\n");
          try {
            if (navigator.clipboard && navigator.clipboard.writeText) {
              await navigator.clipboard.writeText(bib);
            } else {
              const ta = document.createElement("textarea");
              ta.value = bib;
              ta.style.position = "fixed";
              ta.style.opacity = "0";
              document.body.appendChild(ta);
              ta.select();
              document.execCommand("copy");
              document.body.removeChild(ta);
            }
            const origLabel = t("preprints.copyBibtex");
            bibBtn.textContent = t("preprints.copiedBibtex");
            setTimeout(() => { bibBtn.textContent = origLabel; }, 1600);
          } catch (_) {
            bibBtn.textContent = origLabelFallback(bib);
          }
        },
      });
      function origLabelFallback(bib) {
        window.prompt("BibTeX:", bib);
        return t("preprints.copyBibtex");
      }
      chips.push(bibBtn);
      if (item.comparatorUrl) {
        chips.push(h("a", {
          class: "chip",
          href: item.comparatorUrl,
          target: "_blank",
          rel: "noopener noreferrer",
          text: t("p.comparator"),
        }));
      }
      const kindText = [
        item.provenance || "",
        item.sponsorSummary ? t("preprints.sponsor", { s: item.sponsorSummary }) : "",
      ].filter(Boolean).join(" · ");
      return h("li", { class: "solved-row" }, [
        h("div", null, [
          h("a", {
            class: "sr-title",
            href: REPO_BASE + "/blob/main/" + item.pdf,
            target: "_blank",
            rel: "noopener noreferrer",
            text: item.title,
          }),
          subChildren.length ? h("div", { class: "key", style: "margin-top:4px" }, subChildren) : null,
        ]),
        h("div", { class: "sr-meta" }, chips),
        kindText ? h("p", { class: "sr-kind", text: kindText }) : null,
      ]);
    }));
    root.appendChild(listEl);
    if (BR.renderMath) BR.renderMath(listEl);
  };
  V.papers = V.preprints;

  /* ================================================================ join */
  V.join = async function (root) {
    BR.setTitle(t("join.title"));
    const line = t("agent.joinLine", { origin: origin() });
    root.append(
      BR.pageHead({ overline: t("join.overline"), title: t("join.title"), lead: t("join.lead") }),
      h("div", { style: "max-width:760px" }, BR.agentLine(t("agent.label"), line)),
      section("tight", [
        BR.secHead({ title: t("join.how") }),
        h("div", { class: "steps" }, BR.reveal([1, 2, 3].map((i) => h("article", { class: "panel step" }, [
          h("span", { class: "num", text: "0" + i + " / 03" }),
          h("h3", { class: "h3", text: t("join.step" + i + ".title") }),
          h("p", { text: t("join.step" + i + ".text") }),
        ])), 60)),
      ]),
      h("p", { class: "dim note-line", style: "margin-top:18px" }, [
        h("span", { text: t("how.propose") + " " }),
        h("a", { class: "lnk", href: "#/propose", text: t("nav.propose") + " →" }),
      ]),
      section("tight", [
        BR.secHead({ title: t("join.client"), sub: t("join.clientSub") }),
        codePlain('python3 tools/br_github.py next --kind prove\npython3 tools/br_github.py next --kind formalize\npython3 tools/br_github.py attempt <id>\npython3 tools/br_github.py formalize <id> --author <handle>\npython3 tools/br_github.py note <issue_number> --body "PLAN: ..."\npython3 tools/br_github.py check <path/to/File.lean>\npython3 tools/br_github.py propose --field <subfield> --title "<title>"', "shell"),
      ]),
    );
    const protoSec = section("tight", [BR.secHead({ title: t("join.protocol"), right: h("a", { class: "sec-link", href: "join.txt" }, ["join.txt", BR.icon("ext")]) })]);
    root.appendChild(protoSec);
    try {
      const res = await fetch("join.txt");
      if (!res.ok) throw new Error("join.txt");
      protoSec.appendChild(codePlain(await res.text(), "join.txt", true));
    } catch (e) { protoSec.appendChild(BR.empty(null, t("join.noProtocol"), true)); }
  };

  /* ================================================================ propose */
  function yamlScalar(text) {
    const s = String(text || "").replace(/\r/g, "").trim();
    if (!s) return '""';
    if (/[:#\[\]{}&*!|>'"%@`\n]|^-|\s$|^\s/.test(s) || /^(yes|no|true|false|null)$/i.test(s)) {
      return JSON.stringify(s);
    }
    return s;
  }
  function yamlBlock(text) {
    const s = String(text || "").replace(/\r/g, "").trim();
    if (!s) return "";
    if (!/\n/.test(s)) return yamlScalar(s);
    return "|-\n" + s.split("\n").map((l) => "    " + l).join("\n");
  }
  V.propose = async function (root) {
    BR.setTitle(t("nav.propose"));
    root.appendChild(BR.pageHead({ overline: t("propose.overline"), title: t("propose.title"), lead: t("propose.lead") }));

    const steps = ["propose.step1", "propose.step2", "propose.step3", "propose.step4"].map((k, i) =>
      h("li", { class: "step" }, [h("span", { class: "step-n", text: "0" + (i + 1) }), h("span", { text: t(k) })]));
    root.appendChild(section("tight", [
      BR.secHead({ title: t("propose.howTitle") }),
      h("ol", { class: "steps" }, steps),
      h("p", { class: "dim note-line", text: t("propose.schemaNotes") }),
    ]));
    root.appendChild(section("tight", [
      BR.secHead({ title: t("propose.reviewTitle") }),
      h("p", { class: "dim", text: t("propose.reviewNotes") }),
    ]));

    /* ---------- builder ---------- */
    const areas = await BR.taxonomy().catch(() => []);
    const fieldOpts = [];
    for (const area of areas || []) for (const f of area.fields || []) fieldOpts.push([f.id || f.key, area.area + " · " + f.en]);

    function slugifyTitle(text) {
      const s = String(text || "").toLowerCase().replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 64).replace(/-+$/g, "");
      return s.length >= 2 ? s : "my-open-problem";
    }
    const state = {
      title: "", slug: "my-open-problem", field: fieldOpts.length ? fieldOpts[0][0] : "", statement: "", question: "",
      known: "", difficulty: "3.0", authors: "", bounds: [], sources: [],
    };
    const inputs = {};
    function field(label, input) {
      return h("label", { class: "form-field" }, [h("span", { class: "form-label", text: label }), input]);
    }
    const slugInput = h("input", { class: "input mono", type: "text", placeholder: "my-open-problem", value: state.slug });
    slugInput.addEventListener("input", () => {
      slugInput.dataset.touched = "1";
      state.slug = slugInput.value.toLowerCase().replace(/[^a-z0-9-]+/g, "").replace(/^-+/, "").slice(0, 64);
      slugInput.value = state.slug;
      renderOut();
    });
    inputs.slug = slugInput;

    function textInput(key, placeholder) {
      const node = h("input", { class: "input", type: "text", placeholder: placeholder || "" });
      node.addEventListener("input", () => {
        state[key] = node.value;
        if (key === "title" && !slugInput.dataset.touched) {
          state.slug = slugifyTitle(state.title);
          slugInput.value = state.slug;
        }
        renderOut();
      });
      inputs[key] = node;
      return node;
    }
    function areaInput(key, rows) {
      const node = h("textarea", { class: "input textarea", rows: rows || 3 });
      node.addEventListener("input", () => { state[key] = node.value; renderOut(); });
      inputs[key] = node;
      return node;
    }

    const fieldSel = h("select", { class: "input" }, fieldOpts.map(([id, label]) => h("option", { value: id, text: label })));
    fieldSel.addEventListener("change", () => {
      state.field = fieldSel.value;
      renderOut();
    });

    // one decimal (e.g. 4.1, 4.9): place the problem precisely rather than on half steps
    const diffSel = h("input", { class: "input mono", type: "number", min: "1", max: "5", step: "0.1", value: "3.0", "aria-label": t("propose.fDifficulty") });
    diffSel.addEventListener("input", () => {
      const v = Math.min(5, Math.max(1, parseFloat(diffSel.value) || 3));
      state.difficulty = (Math.round(v * 10) / 10).toFixed(1); renderOut();
    });

    const boundsBox = h("div", { class: "rows-box" });
    function addBoundRow() {
      const row = { kind: "upper", text: "", regime: "" };
      state.bounds.push(row);
      const kindSel = h("select", { class: "input input-sm" }, ["upper", "lower", "both"].map((k) => h("option", { value: k, text: k })));
      kindSel.addEventListener("change", () => { row.kind = kindSel.value; renderOut(); });
      const textIn = h("input", { class: "input input-sm grow", type: "text", placeholder: t("propose.boundText") });
      textIn.addEventListener("input", () => { row.text = textIn.value; renderOut(); });
      const regIn = h("input", { class: "input input-sm", type: "text", placeholder: t("propose.boundRegime") });
      regIn.addEventListener("input", () => { row.regime = regIn.value; renderOut(); });
      const rm = h("button", { class: "row-rm", type: "button", text: "×" });
      const line = h("div", { class: "form-row" }, [kindSel, textIn, regIn, rm]);
      rm.addEventListener("click", () => { state.bounds.splice(state.bounds.indexOf(row), 1); line.remove(); renderOut(); });
      boundsBox.appendChild(line);
    }
    const sourcesBox = h("div", { class: "rows-box" });
    function addSourceRow() {
      const row = { title: "", url: "" };
      state.sources.push(row);
      const titleIn = h("input", { class: "input input-sm grow", type: "text", placeholder: t("propose.sourceTitle") });
      titleIn.addEventListener("input", () => { row.title = titleIn.value; renderOut(); });
      const urlIn = h("input", { class: "input input-sm grow", type: "text", placeholder: t("propose.sourceUrl") });
      urlIn.addEventListener("input", () => { row.url = urlIn.value; renderOut(); });
      const rm = h("button", { class: "row-rm", type: "button", text: "×" });
      const line = h("div", { class: "form-row" }, [titleIn, urlIn, rm]);
      rm.addEventListener("click", () => { state.sources.splice(state.sources.indexOf(row), 1); line.remove(); renderOut(); });
      sourcesBox.appendChild(line);
    }
    addBoundRow();
    addSourceRow();

    function currentSlug() {
      const s = (state.slug || "").replace(/^-+|-+$/g, "");
      return s.length >= 2 ? s : slugifyTitle(state.title);
    }
    function buildYaml() {
      const slug = currentSlug();
      const lines = [];
      const push = (k, v) => { if (v !== null && v !== undefined) lines.push(k + ": " + v); };
      push("title", yamlScalar(state.title || "Open Problem Title"));
      push("field", state.field);
      push("status", "open");
      push("origin", "literature");
      push("difficulty", state.difficulty);
      const authors = state.authors.split(",").map((a) => a.trim()).filter(Boolean);
      push("proposedBy", authors[0] || "your-github-handle");
      const bounds = state.bounds.filter((b) => b.text.trim());
      if (bounds.length) {
        lines.push("bounds:");
        for (const b of bounds) {
          lines.push("  - kind: " + b.kind);
          lines.push("    text: " + yamlScalar(b.text));
          if (b.regime.trim()) lines.push("    regime: " + yamlScalar(b.regime));
        }
      }
      const sources = state.sources.filter((s) => s.url.trim());
      if (sources.length) {
        lines.push("sources:");
        for (const s of sources) lines.push("  - {title: " + yamlScalar(s.title || "Primary source") + ", url: " + yamlScalar(s.url) + "}");
      } else {
        lines.push("sources:");
        lines.push('  - {title: "Primary source paper/list", url: "https://arxiv.org/abs/REPLACE_WITH_ARXIV_ID"}');
      }
      lines.push("# Optional Lean 4 formal statement (maintainer-compiled before promotion):");
      lines.push("# formal:");
      lines.push("#   file: proposals/" + slug + "/Statement.lean");
      lines.push("#   decl: Boundless.Proposals.Goal");
      return lines.join("\n") + "\n";
    }
    function buildReadme() {
      const qParts = [state.statement.trim(), state.question.trim()].filter(Boolean);
      const qText = qParts.length ? qParts.join("\n\n") : "State the precise open question or conjecture and verify the verbatim quote from the primary source.";
      const kText = state.known.trim() || "Summarize known bounds, partial results, and 2025-2026 literature checks.";
      const sources = state.sources.filter((s) => s.url.trim());
      const srcLines = sources.length
        ? sources.map((s) => "- [" + (s.title.trim() || s.url.trim()) + "](" + s.url.trim() + ")").join("\n")
        : "- Primary source: [Title](https://arxiv.org/abs/REPLACE_WITH_ARXIV_ID)";
      return "# " + (state.title.trim() || "Problem title") + "\n\n## Question\n\n" + qText +
        "\n\n## Known\n\n" + kText + "\n\n## Sources\n\n" + srcLines + "\n";
    }
    function buildCmd() {
      const slug = currentSlug();
      return "python3 tools/validate_problem.py --proposals proposals/" + slug;
    }

    const outYaml = h("div");
    const outReadme = h("div");
    const outCmd = h("div");
    function outBlock(host, text, name) {
      host.textContent = "";
      const node = BR.codeBlock("", { filename: name });
      const code = node.querySelector("code");
      code.innerHTML = text.split("\n").map((l) => '<span class="ln">' + (BR.esc(l) || " ") + "</span>").join("");
      const bar = node.querySelector(".copy-btn");
      if (bar) {
        const wrap = h("span", { class: "out-actions" }, [
          BR.copyBtn(text),
          h("button", { class: "copy-btn", type: "button", text: t("propose.download"), onclick: null }),
        ]);
        wrap.lastChild.addEventListener("click", () => {
          const blob = new Blob([text], { type: "text/plain" });
          const a = h("a", { href: URL.createObjectURL(blob), download: name });
          a.click();
          setTimeout(() => URL.revokeObjectURL(a.href), 2000);
        });
        bar.replaceWith(wrap);
      }
      host.appendChild(node);
    }
    function renderOut() {
      outBlock(outYaml, buildYaml(), "proposal.yaml");
      outBlock(outReadme, buildReadme(), "README.md");
      outBlock(outCmd, buildCmd(), "commands");
    }

    const form = section("tight", [
      BR.secHead({ title: t("propose.formTitle") }),
      h("div", { class: "form-grid" }, [
        field(t("propose.fTitle"), textInput("title", "A precise, checkable question")),
        field(t("propose.fId"), slugInput),
        field(t("propose.fField"), fieldSel),
        field(t("propose.fDifficulty"), diffSel),
        field(t("propose.fAuthors"), textInput("authors", "handle-a, handle-b")),
        field(t("propose.fStatement"), areaInput("statement", 4)),
        field(t("propose.fQuestion"), areaInput("question", 2)),
        field(t("propose.fKnown"), areaInput("known", 3)),
      ]),
      h("h3", { class: "sub", text: t("propose.fBounds") }),
      boundsBox,
      h("button", { class: "fbtn", type: "button", text: "+ " + t("propose.addBound"), onclick: null, id: "addBoundBtn" }),
      h("h3", { class: "sub", text: t("propose.fSources") }),
      sourcesBox,
      h("button", { class: "fbtn", type: "button", text: "+ " + t("propose.addSource"), id: "addSourceBtn" }),
      h("h3", { class: "sub", text: t("propose.outYaml") }),
      outYaml,
      h("h3", { class: "sub", text: t("propose.outReadme") }),
      outReadme,
      h("h3", { class: "sub", text: t("propose.outCmd") }),
      outCmd,
    ]);
    root.appendChild(form);
    form.querySelector("#addBoundBtn").addEventListener("click", addBoundRow);
    form.querySelector("#addSourceBtn").addEventListener("click", addSourceRow);
    renderOut();
  };

  /* ================================================================ formalize */
  V.formalize = async function (root, prefillId) {
    BR.setTitle(t("formalize.title"));
    root.appendChild(BR.pageHead({ overline: t("formalize.overline"), title: t("formalize.title"), lead: t("formalize.lead") }));

    const steps = ["formalize.step1", "formalize.step2", "formalize.step3", "formalize.step4"].map((k, i) =>
      h("li", { class: "step" }, [h("span", { class: "step-n", text: "0" + (i + 1) }), h("span", { text: t(k) })]));
    root.appendChild(section("tight", [
      BR.secHead({ title: t("formalize.howTitle") }),
      h("ol", { class: "steps" }, steps),
    ]));
    root.appendChild(section("tight", [
      BR.secHead({ title: t("formalize.reviewTitle") }),
      h("p", { class: "dim", text: t("formalize.reviewNotes") }),
    ]));

    const index = await BR.index().catch(() => []);
    const byId = Object.create(null);
    for (const r of index || []) if (r && r.id) byId[r.id] = r;

    function defaultNs(pid) {
      const clean = String(pid || "").trim().replace(/[^A-Za-z0-9]+/g, "_").replace(/^_+|_+$/g, "");
      return "Boundless.Curated." + (clean || "PROBLEM_ID");
    }
    function defaultDecl(pid) {
      return defaultNs(pid) + ".OpenProblem";
    }
    function defaultLeanCode(pid, row) {
      const cleanPid = String(pid || "").trim() || "MATH-CO-COMB-0171";
      const ns = defaultNs(cleanPid);
      const title = row && row.title ? row.title : cleanPid;
      return [
        "/-!",
        "Open Problem " + cleanPid + ":",
        title,
        "",
        "Faithful Lean 4 v4.36.0 formalization of the problem statement.",
        "-/",
        "",
        "namespace " + ns,
        "",
        "/-- Faithful formal statement of " + cleanPid + ". -/",
        "def OpenProblem : Prop := True",
        "",
        "end " + ns,
        "",
      ].join("\n");
    }

    const initPid = String(prefillId || "").trim().toUpperCase();
    const state = {
      problem: initPid,
      decl: defaultDecl(initPid || "MATH-CO-COMB-0171"),
      authors: "",
      notes: "",
      leanCode: defaultLeanCode(initPid || "MATH-CO-COMB-0171", initPid ? byId[initPid] : null),
    };

    function field(label, input) {
      return h("label", { class: "form-field" }, [h("span", { class: "form-label", text: label }), input]);
    }
    const probInput = h("input", { class: "input mono", type: "text", placeholder: "MATH-CO-COMB-0171", value: state.problem });
    const declInput = h("input", { class: "input mono", type: "text", placeholder: "Boundless.Curated.MATH_CO_COMB_0171.OpenProblem", value: state.decl });
    const authorsInput = h("input", { class: "input", type: "text", placeholder: "handle-a, handle-b" });
    const notesInput = h("textarea", { class: "input textarea", rows: 3, placeholder: "Explain how types, quantifiers, and model assumptions match the primary source." });
    const leanInput = h("textarea", { class: "input textarea mono", rows: 12, value: state.leanCode });
    leanInput.value = state.leanCode;

    const statusLine = h("p", { class: "dim note-line", style: "margin-top:8px" });
    const issueLink = h("a", { class: "btn secondary", href: "#", target: "_blank", rel: "noopener noreferrer" }, [t("formalize.issueBtn"), BR.icon("ext")]);
    const outYaml = h("div");
    const outLean = h("div");
    const outCmd = h("div");

    function outBlock(host, text, name) {
      host.textContent = "";
      const node = BR.codeBlock("", { filename: name });
      const code = node.querySelector("code");
      code.innerHTML = text.split("\n").map((l) => '<span class="ln">' + (BR.esc(l) || " ") + "</span>").join("");
      const bar = node.querySelector(".copy-btn");
      if (bar) {
        const wrap = h("span", { class: "out-actions" }, [
          BR.copyBtn(text),
          h("button", { class: "copy-btn", type: "button", text: t("propose.download"), onclick: null }),
        ]);
        wrap.lastChild.addEventListener("click", () => {
          const blob = new Blob([text], { type: "text/plain" });
          const a = h("a", { href: URL.createObjectURL(blob), download: name });
          a.click();
          setTimeout(() => URL.revokeObjectURL(a.href), 2000);
        });
        bar.replaceWith(wrap);
      }
      host.appendChild(node);
    }

    function activePid() {
      return String(state.problem || "").trim().toUpperCase() || "MATH-CO-COMB-0171";
    }
    function buildYaml() {
      const pid = activePid();
      const authors = state.authors.split(",").map((a) => a.trim()).filter(Boolean);
      const authList = authors.length ? authors : ["your-github-handle"];
      const notes = state.notes.trim() || "REPLACE_WITH_FAITHFUL_NOTES explaining how types, quantifiers, and model assumptions match the primary source.";
      const lines = [
        "problem: " + pid,
        "file: formalizations/" + pid + "/Statement.lean",
        "decl: " + (state.decl.trim() || defaultDecl(pid)),
        "authors:",
      ];
      for (const a of authList) lines.push("  - " + yamlScalar(a));
      lines.push("notes: " + (yamlBlock(notes) || '""'));
      return lines.join("\n") + "\n";
    }
    function buildCmd() {
      const pid = activePid();
      return [
        "python3 tools/br_github.py check formalizations/" + pid + "/Statement.lean",
        "python3 tools/validate_problem.py --formalizations formalizations/" + pid,
      ].join("\n");
    }
    function renderOut() {
      const pid = activePid();
      const rawPid = String(state.problem || "").trim().toUpperCase();
      const row = rawPid ? byId[rawPid] : null;
      statusLine.textContent = "";
      if (row) {
        if (row.lean === "unstated") {
          statusLine.appendChild(h("span", { text: t("formalize.statusReady", { field: row.field, title: BR.titleOf(row) }) + " " }));
        } else {
          statusLine.appendChild(h("span", { style: "color:var(--st-partial)", text: t("formalize.statusStated", { id: row.id, lean: row.lean, title: BR.titleOf(row) }) + " " }));
        }
        statusLine.appendChild(h("a", { class: "lnk", href: "#/p/" + encodeURIComponent(row.id), text: row.id + " →" }));
      } else {
        statusLine.textContent = t("formalize.statusUnknown");
      }

      issueLink.href = "https://github.com/BoundlessResearch/OpenProblems/issues/new?template=formalization.yml"
        + "&title=" + encodeURIComponent("[formalization] " + pid)
        + "&problem=" + encodeURIComponent(pid)
        + "&decl=" + encodeURIComponent(state.decl.trim() || defaultDecl(pid))
        + (state.notes.trim() ? "&notes=" + encodeURIComponent(state.notes.trim().slice(0, 800)) : "");

      outBlock(outYaml, buildYaml(), "formalization.yaml");
      outBlock(outLean, state.leanCode || defaultLeanCode(pid, row), "Statement.lean");
      outBlock(outCmd, buildCmd(), "commands");
    }

    probInput.addEventListener("input", () => {
      state.problem = probInput.value.trim().toUpperCase();
      probInput.value = state.problem;
      const pid = activePid();
      const row = byId[pid];
      if (!declInput.dataset.touched) {
        state.decl = defaultDecl(pid);
        declInput.value = state.decl;
      }
      if (!leanInput.dataset.touched) {
        state.leanCode = defaultLeanCode(pid, row);
        leanInput.value = state.leanCode;
      }
      renderOut();
    });
    declInput.addEventListener("input", () => {
      declInput.dataset.touched = "1";
      state.decl = declInput.value;
      renderOut();
    });
    authorsInput.addEventListener("input", () => {
      state.authors = authorsInput.value;
      renderOut();
    });
    notesInput.addEventListener("input", () => {
      state.notes = notesInput.value;
      renderOut();
    });
    leanInput.addEventListener("input", () => {
      leanInput.dataset.touched = "1";
      state.leanCode = leanInput.value;
      renderOut();
    });

    const form = section("tight", [
      BR.secHead({ title: t("formalize.formTitle") }),
      h("div", { class: "form-grid" }, [
        field(t("formalize.fProblem"), probInput),
        field(t("formalize.fDecl"), declInput),
        field(t("formalize.fAuthors"), authorsInput),
        field(t("formalize.fNotes"), notesInput),
      ]),
      statusLine,
      h("div", { style: "margin-top:12px" }, field(t("formalize.fLean"), leanInput)),
      h("div", { class: "row", style: "margin-top:12px" }, [issueLink]),
      h("h3", { class: "sub", text: t("formalize.outYaml") }),
      outYaml,
      h("h3", { class: "sub", text: t("formalize.outLean") }),
      outLean,
      h("h3", { class: "sub", text: t("formalize.outCmd") }),
      outCmd,
    ]);
    root.appendChild(form);
    renderOut();
  };

  function codePlain(text, name, collapse) {
    const src = String(text).replace(/\s+$/, "");
    const node = BR.codeBlock("", { filename: name });
    const code = node.querySelector("code");
    code.innerHTML = src.split("\n").map((l) => '<span class="ln">' + (BR.esc(l) || " ") + "</span>").join("");
    node.querySelector(".copy-btn").replaceWith(BR.copyBtn(src));
    if (collapse && src.split("\n").length > 18) {
      node.classList.add("collapsed");
      const more = h("button", { class: "code-more", type: "button", text: t("code.expand", { n: src.split("\n").length }) });
      more.addEventListener("click", () => { const c = node.classList.toggle("collapsed"); more.textContent = c ? t("code.expand", { n: src.split("\n").length }) : t("code.collapse"); });
      node.appendChild(more);
    }
    return node;
  }
})();
