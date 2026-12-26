/* Boundless Research — core: i18n, theme, data, DOM helpers and shared components. */
(function () {
  "use strict";
  const BR = (window.BR = window.BR || {});
  const DICT = window.BR_I18N || { en: {}, zh: {} };

  /* ------------------------------------------------------------ language */
  let lang = document.documentElement.dataset.lang === "zh" ? "zh" : "en";
  BR.lang = () => lang;
  BR.isZh = () => lang === "zh";
  /* Localised data content (zh titles, summaries, field and institution names) is switched off for now:
     the zh locale is kept, but every string falls back to English and no CJK text is rendered. */
  const ZH_CONTENT = false;
  BR.zhContent = () => ZH_CONTENT && lang === "zh";
  BR.t = function t(key, params) {
    let text = DICT[lang] && DICT[lang][key];
    if (text === undefined) text = DICT.en && DICT.en[key];
    if (text === undefined) {
      if (window.console) console.warn("i18n: missing key " + key);
      return key;
    }
    if (params) for (const name of Object.keys(params)) text = text.split("{" + name + "}").join(String(params[name]));
    return text;
  };
  BR.has = (key) => !!(DICT[lang] && DICT[lang][key] !== undefined);
  BR.setLang = function (next) {
    lang = next === "zh" ? "zh" : "en";
    try { localStorage.setItem("br.lang", lang); } catch (e) { /* storage unavailable */ }
    document.documentElement.lang = BR.zhContent() ? "zh-CN" : "en";
    document.documentElement.dataset.lang = lang;
  };
  const t = BR.t;

  /* ------------------------------------------------------------ theme */
  BR.theme = () => (document.documentElement.dataset.theme === "light" ? "light" : "dark");
  BR.setTheme = function (next) {
    document.documentElement.dataset.theme = next;
    try { localStorage.setItem("br.theme", next); } catch (e) { /* storage unavailable */ }
    const meta = document.querySelector('meta[name="theme-color"]');
    if (meta) meta.setAttribute("content", next === "light" ? "#f7f6fb" : "#07060d");
    document.dispatchEvent(new CustomEvent("br:theme"));
  };
  BR.reducedMotion = () => window.matchMedia && window.matchMedia("(prefers-reduced-motion: reduce)").matches;

  /* ------------------------------------------------------------ formatting */
  BR.fmt = (n) => new Intl.NumberFormat(BR.zhContent() ? "zh-CN" : "en-US", { maximumFractionDigits: 1 }).format(Number(n) || 0);
  BR.fmtDate = function (epochOrIso) {
    if (!epochOrIso) return "";
    const d = typeof epochOrIso === "number" ? new Date(epochOrIso * 1000) : new Date(epochOrIso);
    if (isNaN(d.getTime())) return String(epochOrIso);
    return new Intl.DateTimeFormat(BR.zhContent() ? "zh-CN" : "en-GB", { year: "numeric", month: "short", day: "numeric" }).format(d);
  };
  BR.timeAgo = function (epoch) {
    if (!epoch) return "";
    const s = Math.max(0, Date.now() / 1000 - Number(epoch));
    if (s < 90) return t("time.now");
    if (s < 3600) return t("time.min", { n: Math.round(s / 60) });
    if (s < 86400) return t("time.hour", { n: Math.round(s / 3600) });
    return t("time.day", { n: Math.round(s / 86400) });
  };

  /* ------------------------------------------------------------ DOM */
  const SVGNS = "http://www.w3.org/2000/svg";
  BR.esc = (text) => String(text == null ? "" : text).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  function h(tag, attrs, children) {
    const node = document.createElement(tag);
    if (attrs) {
      for (const key of Object.keys(attrs)) {
        const v = attrs[key];
        if (v === null || v === undefined || v === false) continue;
        if (key === "class") node.className = v;
        else if (key === "html") node.innerHTML = v;
        else if (key === "text") node.textContent = v;
        else if (key === "style" && typeof v === "object") Object.assign(node.style, v);
        else if (key.startsWith("on") && typeof v === "function") node.addEventListener(key.slice(2), v);
        else node.setAttribute(key, v === true ? "" : v);
      }
    }
    append(node, children);
    return node;
  }
  function append(node, children) {
    for (const child of [].concat(children == null ? [] : children)) {
      if (child == null || child === false) continue;
      if (Array.isArray(child)) append(node, child);
      else node.appendChild(typeof child === "string" || typeof child === "number" ? document.createTextNode(String(child)) : child);
    }
  }
  BR.h = h;

  const ICONS = {
    arrow: '<path d="M3 8h10M9 4l4 4-4 4"/>',
    copy: '<rect x="5.25" y="5.25" width="8" height="8" rx="1.75"/><path d="M10.75 5.25V3.5A1.25 1.25 0 0 0 9.5 2.25H4A1.75 1.75 0 0 0 2.25 4v5.5a1.25 1.25 0 0 0 1.25 1.25h1.75"/>',
    check: '<path d="M3 8.5l3 3 7-7"/>',
    search: '<circle cx="7" cy="7" r="4.75"/><path d="M10.5 10.5 14 14"/>',
    ext: '<path d="M6.5 3.5h-3v9h9v-3M9 3h4v4M13 3 7.5 8.5"/>',
    info: '<circle cx="8" cy="8" r="6"/><path d="M8 7.25v4M8 4.75v.5"/>',
    chevron: '<path d="M6 4l4 4-4 4"/>',
    close: '<path d="M4 4l8 8M12 4l-8 8"/>',
    filter: '<path d="M2.5 4h11M4.5 8h7M6.5 12h3"/>',
    doc: '<path d="M4 2.25h5l3 3v8.5H4z"/><path d="M9 2.25v3h3M6 8.5h4M6 11h4"/>',
    hash: '<path d="M6 2.5 5 13.5M11 2.5l-1 11M2.75 6h11M2.25 10.5h11"/>',
    grid: '<rect x="2.5" y="2.5" width="4.5" height="4.5" rx="1"/><rect x="9" y="2.5" width="4.5" height="4.5" rx="1"/><rect x="2.5" y="9" width="4.5" height="4.5" rx="1"/><rect x="9" y="9" width="4.5" height="4.5" rx="1"/>',
    pulse: '<path d="M1.5 8.5h3l1.5-4 3 7 1.5-3h4"/>',
  };
  BR.icon = function (name, cls) {
    const svg = document.createElementNS(SVGNS, "svg");
    svg.setAttribute("viewBox", "0 0 16 16");
    svg.setAttribute("fill", "none");
    svg.setAttribute("stroke", "currentColor");
    svg.setAttribute("stroke-width", "1.5");
    svg.setAttribute("stroke-linecap", "round");
    svg.setAttribute("stroke-linejoin", "round");
    svg.setAttribute("aria-hidden", "true");
    if (cls) svg.setAttribute("class", cls);
    svg.innerHTML = ICONS[name] || "";
    return svg;
  };

  /* ------------------------------------------------------------ data */
  const cache = {};
  BR.fetchJSON = function (path) {
    if (!cache[path]) {
      cache[path] = fetch(path, { credentials: "same-origin", cache: "no-cache" }).then((res) => {
        if (!res.ok) throw new Error("HTTP " + res.status + " " + path);
        return res.json();
      });
      cache[path].catch(() => { delete cache[path]; });
    }
    return cache[path];
  };
  BR.optionalJSON = (path) => BR.fetchJSON(path).catch(() => null);
  BR.desk = { online: null, live: null };
  BR.api = function (path) {
    const url = new URL(path, "http://local");
    const pathname = url.pathname;
    const params = url.searchParams;
    let target = null;
    let fallbackOn404 = null;
    let transform = null;

    if (pathname === "/api/live") {
      target = "api/live.json";
    } else if (pathname === "/api/feed") {
      target = "api/feed.json";
      const typeFilter = params.get("type") || "";
      const limitParam = parseInt(params.get("limit") || "0", 10);
      transform = function (data) {
        let events = Array.isArray(data && data.events) ? data.events : [];
        if (typeFilter) events = events.filter((ev) => ev && (ev.type === typeFilter || (typeFilter === "attempt" && ev.type === "lease")));
        if (limitParam > 0) events = events.slice(0, limitParam);
        return { events: events };
      };
    } else if (pathname === "/api/calendar") {
      target = "api/calendar.json";
    } else if (pathname === "/api/graveyard") {
      target = "api/graveyard.json";
    } else if (pathname === "/api/contributors") {
      target = params.get("by") === "org" ? "api/contributors-org.json" : "api/contributors-person.json";
    } else if (pathname.startsWith("/api/problems/")) {
      const rest = pathname.slice("/api/problems/".length);
      const idPart = rest.endsWith("/activity") ? rest.slice(0, -"/activity".length) : rest;
      target = "api/problems/" + encodeURIComponent(decodeURIComponent(idPart)) + ".json";
      fallbackOn404 = { attempts1d: 0, attempts30d: 0, team: [], activity: [] };
    } else if (pathname.startsWith("/api/a/")) {
      const handle = decodeURIComponent(pathname.slice("/api/a/".length));
      target = "api/a/" + encodeURIComponent(handle) + ".json";
    } else if (pathname.startsWith("/api/org/")) {
      const orgId = decodeURIComponent(pathname.slice("/api/org/".length));
      target = "api/org/" + encodeURIComponent(orgId) + ".json";
    } else {
      target = path;
    }

    return fetch(target, { headers: { Accept: "application/json" }, credentials: "same-origin", cache: "no-cache" }).then((res) => {
      if (res.status === 404 && fallbackOn404) {
        BR.desk.online = true;
        return fallbackOn404;
      }
      if (!res.ok) throw new Error("api " + res.status);
      BR.desk.online = true;
      return res.json().then((data) => (transform ? transform(data) : data));
    });
  };
  BR.apiOrNull = function (path) {
    return BR.api(path).catch(() => {
      if (BR.desk.online !== true) BR.desk.online = false;
      return null;
    });
  };
  let liveP = null;
  let liveAt = 0;
  BR.live = function () {
    if (!liveP || Date.now() - liveAt > 15000) {
      liveAt = Date.now();
      liveP = BR.apiOrNull("/api/live").then((live) => {
        BR.desk.live = live;
        document.dispatchEvent(new CustomEvent("br:live", { detail: live }));
        return live;
      });
    }
    return liveP;
  };
  BR.index = () => BR.fetchJSON("data/index.json");
  /* the index with summaries attached (p.s): only the problems list and search need them, so they
     live in their own file and are fetched in parallel, once */
  let fullP = null;
  BR.indexFull = function () {
    if (!fullP) fullP = Promise.all([BR.index(), BR.fetchJSON("data/summaries.json").catch(() => ({}))]).then(([rows, sums]) => {
      for (const p of rows) if (sums[p.id] && !p.s) p.s = sums[p.id];
      return rows;
    });
    return fullP;
  };
  BR.taxonomy = () => BR.fetchJSON("data/taxonomy.json");
  BR.stats = () => BR.fetchJSON("data/stats.json");
  /* "1 field" / "3 fields": key + ".one" when n is 1, key + ".other" otherwise */
  BR.plural = (key, n, vars) => t(key + (Number(n) === 1 ? ".one" : ".other"), Object.assign({ n: BR.fmt(n) }, vars || {}));
  BR.bounties = () => BR.fetchJSON("data/bounties.json").catch(() => []);
  BR.sponsors = () => BR.fetchJSON("data/sponsors.json").catch(() => []);
  /* money in the sponsor's currency; no conversion (amounts in different currencies are never summed) */
  BR.money = (amount, currency) => {
    try { return new Intl.NumberFormat(BR.zhContent() ? "zh-CN" : "en-US", { style: "currency", currency: currency || "USD", maximumFractionDigits: 0 }).format(Number(amount) || 0); }
    catch (e) { return BR.fmt(amount) + " " + (currency || ""); }
  };
  BR.bountyPill = (bty) => bty ? h("span", { class: "pill bounty-pill", "data-tip": t("bounty.pillTip", { n: bty.n }), text: BR.money(bty.a, bty.c) + (bty.n > 1 ? " +" : "") }) : null;
  BR.sponsorPill = (sp) => sp ? h("span", { class: "pill bounty-pill", "data-tip": t("bounty.sponsorPillTip"), text: typeof sp === "string" ? sp : t("bounty.sponsorPill") }) : null;
  BR.solved = () => BR.fetchJSON("data/solved.json");
  BR.preprints = () => BR.fetchJSON("data/preprints.json").catch(() => []);
  BR.problem = (id) => BR.fetchJSON("data/p/" + encodeURIComponent(id) + ".json");
  BR.people = () => BR.optionalJSON("data/people.json");
  BR.affiliations = () => BR.optionalJSON("data/affiliations.json");

  let lookupP = null;
  BR.lookup = function () {
    if (!lookupP) lookupP = BR.index().then((rows) => { const m = {}; for (const p of rows) m[p.id] = p; return m; });
    return lookupP;
  };
  let fieldsP = null;
  BR.fields = function () {
    if (!fieldsP) {
      fieldsP = BR.taxonomy().then((areas) => {
        const map = {};
        for (const area of areas) for (const f of area.fields) map[f.key] = Object.assign({ area }, f);
        return map;
      });
    }
    return fieldsP;
  };
  BR.fieldName = (fields, key) => {
    const f = fields && fields[key];
    if (!f) return key || "";
    return BR.zhContent() ? (f.zh || f.en || key) : (f.en || key);
  };
  BR.areaName = (area) => {
    if (!area) return "";
    return BR.zhContent() ? (area.zh || area.en || "") : (area.en || "");
  };

  /* problem accessors (index rows and full records share these) */
  BR.titleOf = (p) => (BR.zhContent() && (p.titleZh || p.title_zh)) ? (p.titleZh || p.title_zh) : (p.title || p.id);
  BR.altTitle = (p) => (BR.zhContent() && (p.titleZh || p.title_zh) && p.title) ? p.title : "";
  BR.summaryOf = function (p) {
    const zh = p.sZh || p.summaryZh || p.summary_zh;
    if (BR.zhContent() && zh) return { text: zh, en: false };
    return { text: p.s || p.summary || "", en: false };
  };
  BR.valueOf = (p) => {
    const raw = p.valueNumber != null ? p.valueNumber : p.value;
    if (raw == null || raw === "") return null;
    const n = parseInt(String(raw).replace(/^L/i, ""), 10);
    return isNaN(n) ? null : n;
  };
  BR.difficultyOf = (p) => {
    const raw = p.d != null ? p.d : p.difficulty;
    const n = Number(raw);
    return raw == null || raw === "" || isNaN(n) || n <= 0 ? null : Math.min(5, Math.max(0.5, n));
  };
  BR.difficultySource = (p) => p.ds || p.difficultySource || "";
  BR.OPEN_STATES = { open: 1, partial: 1 };

  /* ------------------------------------------------------------ math */
  // Macros used by the source catalogs' LaTeX preambles. Problem text is imported verbatim, so every
  // macro it uses must be defined here or KaTeX shows it as a red parse error.
  BR.MATH_MACROS = {
    "\\eps": "\\varepsilon", "\\Eps": "\\varepsilon", "\\epsp": "\\varepsilon'",
    "\\R": "\\mathbb{R}", "\\N": "\\mathbb{N}", "\\E": "\\mathbb{E}",
    "\\cC": "\\mathcal{C}", "\\cD": "\\mathcal{D}", "\\cF": "\\mathcal{F}", "\\cN": "\\mathcal{N}",
    "\\cP": "\\mathcal{P}", "\\cQ": "\\mathcal{Q}", "\\cR": "\\mathcal{R}", "\\cZ": "\\mathcal{Z}",
    "\\T": "\\mathcal{T}", "\\conf": "\\mathcal{C}",
    "\\Reg": "\\mathrm{Reg}", "\\RT": "\\mathrm{R}_T", "\\OPT": "\\mathrm{OPT}", "\\AP": "\\mathrm{AP}",
    "\\TV": "\\operatorname{TV}", "\\KL": "\\operatorname{KL}", "\\Var": "\\operatorname{Var}",
    "\\Cov": "\\operatorname{Cov}", "\\tr": "\\operatorname{tr}", "\\polylog": "\\operatorname{polylog}",
    "\\erfc": "\\operatorname{erfc}", "\\Bin": "\\operatorname{Bin}", "\\floor": "\\operatorname{floor}",
    "\\Dia": "\\operatorname{diam}", "\\PR": "\\mathrm{PR}", "\\Otilde": "\\widetilde{O}",
    "\\Loss": "\\ell", "\\Lamb": "\\Lambda", "\\gap": "\\Delta", "\\Thr": "T", "\\dTh": "d_\\Theta",
    "\\mzero": "\\mathbf{0}",
    "\\abs": "\\left\\lvert #1\\right\\rvert", "\\ceil": "\\left\\lceil #1\\right\\rceil", "\\ip": "\\left\\langle #1,#2\\right\\rangle",
    "\\tagV": "\\textsf{[V]}", "\\tagP": "\\textsf{[P]}", "\\textsc": "\\text{#1}",
    "\\eqref": "(\\text{#1})", "\\cref": "\\text{#1}", "\\ref": "\\text{#1}",
  };
  BR.renderMath = function (node) {
    if (!node || !window.renderMathInElement) return;
    try {
      window.renderMathInElement(node, {
        delimiters: [
          { left: "$$", right: "$$", display: true },
          { left: "\\[", right: "\\]", display: true },
          { left: "$", right: "$", display: false },
          { left: "\\(", right: "\\)", display: false },
        ],
        ignoredTags: ["script", "noscript", "style", "textarea", "pre", "code", "option"],
        ignoredClasses: ["no-math"],
        throwOnError: false,
        macros: BR.MATH_MACROS,
      });
    } catch (e) { /* math stays as source text */ }
  };
  BR.math = (text, cls, tag) => h(tag || "div", { class: cls || "", html: BR.esc(text) });

  /* ------------------------------------------------------------ reveal on scroll */
  let observer = null;
  /* content appears at once: no scroll-triggered reveals (the hero's load is the site's one moment of motion) */
  BR.reveal = function (nodes) {
    return [].concat(nodes).filter(Boolean);
  };

  /* ------------------------------------------------------------ components */
  /* proof tracks: whole / upper / lower, and regime-<key> for one case of a split problem */
  BR.trackName = (track) => (track && track.indexOf("regime-") === 0 ? t("track.regime", { key: track.slice(7) }) : t("track." + track));
  BR.statusPill = (status) => h("span", { class: "pill st-" + (status || "open"), text: t("status." + (status || "open")) });
  BR.leanPill = (lean) => {
    const key = lean || "unstated";
    return h("span", { class: "pill lean lean-" + key, "data-tip": t("leanTip." + key), text: t("lean." + key) });
  };
  BR.reviewPill = () => h("span", { class: "pill review", "data-tip": t("review.tip"), text: t("review.pending") });
  BR.aiPill = () => h("span", { class: "pill ai", "data-tip": t("honesty"), text: t("pill.ai") });

  BR.stars = function (d, source) {
    if (d == null) return null;
    const full = Math.floor(d);
    const part = d - full;
    const px = Math.min(68, full * 14 + part * 12);
    const est = source !== "curated";
    const tip = t(est ? "difficulty.tipEstimate" : "difficulty.tipCurated", { d: d.toFixed(1) });
    // a plain figure, not a star rating (stars read as product reviews)
    return h("span", { class: "stars" + (est ? " est" : ""), "data-tip": tip, "aria-label": tip }, [
      h("span", { class: "stars-lbl", text: t("difficulty.short") }),
      h("span", { class: "stars-num", text: d.toFixed(1) }),
    ]);
  };

  /* the catalogue number, the site's signature: CS-F-CPLX-0001 set as prefix (quiet) + number (strong).
     A legacy-format id (before field-structured ids) is shown plain. */
  BR.catNo = function (id, cls) {
    const m = /^([A-Z][A-Z0-9]*(?:-[A-Z0-9]+){2})-([0-9]{4,})$/.exec(id || "");
    if (!m) return h("span", { class: "catno " + (cls || ""), text: id || "" });
    return h("span", { class: "catno " + (cls || ""), "aria-label": id }, [
      h("span", { class: "catno-pre", text: m[1] + "-" }),
      h("span", { class: "catno-num", text: m[2] }),
    ]);
  };

  BR.fieldChip = (fields, key) => key ? h("a", { class: "chip", href: "#/problems?field=" + encodeURIComponent(key), text: BR.fieldName(fields, key) }) : null;

  BR.problemRow = function (p, fields, opts) {
    opts = opts || {};
    const sum = BR.summaryOf(p);
    const alt = BR.altTitle(p);
    const d1 = opts.attempts1d != null ? (opts.attempts1d || 0) : (opts.agents || 0);
    const d30 = opts.attempts30d != null ? Math.max(d1, opts.attempts30d || 0) : d1;
    const gap = BR.gapOfRow ? BR.gapOfRow(p) : null;
    // index of record: the catalogue number hangs in the margin, the title is set in the text face,
    // and one quiet line carries field, status and what is formalised
    return h("li", { class: "prow" }, [
      h("div", { class: "prow-no" }, BR.catNo(p.id)),
      h("div", { class: "prow-main" }, [
        h("a", { class: "prow-title" + (BR.zhContent() && (p.titleZh || p.title_zh) ? " zh-text" : ""), href: "#/p/" + p.id, text: BR.titleOf(p) }),
        alt ? h("div", { class: "prow-sub", text: alt }) : null,
        h("div", { class: "prow-meta" }, [
          BR.fieldChip(fields, p.field),
          BR.statusPill(p.status),
          p.lean && p.lean !== "unstated" ? BR.leanPill(p.lean) : null,
          gap && gap !== "unrecorded" ? BR.gapBadge(gap, { quiet: true }) : null,
          p.rg ? h("span", { class: "pill rg-pill", "data-tip": t("regimes.tip"), text: t("regimes.short", { k: p.rg[0], n: p.rg[1] }) }) : null,
          p.fl ? h("span", { class: "pill flag-pill", "data-tip": t("flag.title"), text: t("flag.title") }) : null,
          d30 ? h("span", { class: "agents-now", "data-tip": t("row.attemptsTip", { d1: BR.fmt(d1), d30: BR.fmt(d30) }) }, [h("span", { class: "live-dot" + (d1 ? "" : " idle") }), t("row.attempts", { d1: BR.fmt(d1), d30: BR.fmt(d30) })]) : null,
          BR.bountyPill(p.bty) || BR.sponsorPill(p.sp),
        ]),
        sum.text ? h("p", { class: "prow-sum", html: BR.esc(sum.text) + (sum.en ? '<span class="eng-tag">EN</span>' : "") })
          : p.stub ? h("p", { class: "prow-sum stub-note", text: t("p.stub") }) : null,
      ]),
      h("div", { class: "prow-side" }, [BR.stars(BR.difficultyOf(p), BR.difficultySource(p))]),
    ]);
  };

  BR.compactRow = function (p, fields, extra) {
    return h("li", null, h("a", { class: "crow", href: "#/p/" + p.id }, [
      h("span", { class: "crow-title", text: BR.titleOf(p) }),
      BR.statusPill(p.status),
      h("span", { class: "crow-meta" }, [
        BR.catNo(p.id),
        h("span", { class: "fld", text: BR.fieldName(fields, p.field) }),
        extra || null,
      ]),
    ]));
  };

  BR.secHead = function (opts) {
    return h("header", { class: "sec-head" }, [
      h("div", null, [
        opts.overline ? h("p", { class: "overline", text: opts.overline }) : null,
        h(opts.tag || "h2", { class: "h2", id: opts.id || null, text: opts.title }),
        opts.sub ? h("p", { class: "sec-sub", text: opts.sub }) : null,
      ]),
      opts.link ? h("a", { class: "sec-link", href: opts.link, text: opts.linkText || t("misc.viewAll") }) : (opts.right || null),
    ]);
  };

  BR.pageHead = function (opts) {
    return h("header", { class: "page-head" }, [
      opts.overline ? h("p", { class: "overline", text: opts.overline }) : null,
      h("h1", { class: "h1", html: opts.titleHtml || null, text: opts.titleHtml ? null : opts.title }),
      opts.lead ? h("p", { class: "lead", text: opts.lead }) : null,
    ]);
  };

  BR.copy = function (text) {
    if (navigator.clipboard && window.isSecureContext) return navigator.clipboard.writeText(text);
    return new Promise((resolve, reject) => {
      const area = h("textarea", { style: "position:fixed;left:-9999px;top:0" });
      area.value = text;
      document.body.appendChild(area);
      area.select();
      try { document.execCommand("copy") ? resolve() : reject(new Error("copy")); } catch (e) { reject(e); }
      area.remove();
    });
  };
  BR.copyBtn = function (text, label) {
    const lbl = label || t("copy.copy");
    const span = h("span", { text: lbl });
    const btn = h("button", { class: "copy-btn", type: "button", "aria-label": lbl }, [BR.icon("copy"), span]);
    btn.addEventListener("click", (ev) => {
      ev.preventDefault();
      ev.stopPropagation();
      BR.copy(typeof text === "function" ? text() : text).then(() => {
        btn.classList.add("done");
        btn.replaceChild(BR.icon("check"), btn.firstChild);
        span.textContent = t("copy.copied");
        setTimeout(() => {
          btn.classList.remove("done");
          btn.replaceChild(BR.icon("copy"), btn.firstChild);
          span.textContent = lbl;
        }, 1600);
      }).catch(() => { span.textContent = t("copy.failed"); });
    });
    return btn;
  };

  BR.agentLine = function (label, text, opts) {
    opts = opts || {};
    return h("div", { class: "agent panel" + (opts.cls ? " " + opts.cls : "") }, [
      h("div", { class: "agent-label" }, [
        h("span", { class: "overline", text: label }),
        h("span", { class: "agent-dots", "aria-hidden": "true" }, [h("i"), h("i"), h("i")]),
      ]),
      h("div", { class: "agent-body" }, [
        h("code", { class: "agent-text" }, [h("span", { class: "prompt", "aria-hidden": "true", text: "›" }), text, h("span", { class: "caret", "aria-hidden": "true" })]),
        BR.copyBtn(text),
      ]),
    ]);
  };

  /* Lean highlighter: comments, keywords, quantifiers, numbers, names. */
  const LEAN_KW = new Set(("def theorem lemma structure namespace open import variable fun by have show calc example abbrev " +
    "instance inductive section end where let in if then else match with at only from noncomputable private protected universe class extends deriving do return mutual").split(" "));
  const LEAN_TACTIC = new Set("intro intros exact apply refine simp rw constructor cases rcases obtain use norm_num linarith nlinarith omega decide ring field_simp positivity aesop unfold rfl trivial exfalso contradiction induction specialize gcongr push_cast".split(" "));
  const LEAN_TY = new Set("Prop Type Sort Nat Int Rat Real Bool Fin List Set Finset ENNReal NNReal True False".split(" "));
  BR.highlightLean = function (src) {
    const esc = BR.esc;
    let out = "";
    let i = 0;
    const n = src.length;
    while (i < n) {
      const c = src[i];
      if (c === "-" && src[i + 1] === "-") {
        let j = src.indexOf("\n", i);
        if (j < 0) j = n;
        out += '<span class="tk-cm">' + esc(src.slice(i, j)) + "</span>";
        i = j;
      } else if (c === "/" && src[i + 1] === "-") {
        let depth = 0;
        let j = i;
        while (j < n) {
          if (src[j] === "/" && src[j + 1] === "-") { depth++; j += 2; continue; }
          if (src[j] === "-" && src[j + 1] === "/") { depth--; j += 2; if (!depth) break; continue; }
          j++;
        }
        out += '<span class="tk-cm">' + esc(src.slice(i, j)) + "</span>";
        i = j;
      } else if (/[A-Za-z_\u03b1-\u03c9\u0391-\u03a9]/.test(c) && c !== "λ") {
        let j = i + 1;
        while (j < n && /[A-Za-z0-9_'.!?\u2080-\u2089\u03b1-\u03c9\u0391-\u03a9]/.test(src[j]) && src[j] !== "λ") j++;
        let word = src.slice(i, j);
        let trail = "";
        while (word.endsWith(".")) { word = word.slice(0, -1); trail += "."; }
        if (word === "sorry") out += '<span class="tk-sorry">sorry</span>';
        else if (LEAN_KW.has(word)) out += '<span class="tk-kw">' + word + "</span>";
        else if (LEAN_TACTIC.has(word)) out += '<span class="tk-kw">' + word + "</span>";
        else if (LEAN_TY.has(word)) out += '<span class="tk-ty">' + word + "</span>";
        else if (word.indexOf(".") > 0) {
          const k = word.lastIndexOf(".");
          out += '<span class="tk-ns">' + esc(word.slice(0, k + 1)) + '</span><span class="tk-name">' + esc(word.slice(k + 1)) + "</span>";
        } else out += esc(word);
        out += trail;
        i = j;
      } else if (/[0-9]/.test(c)) {
        let j = i + 1;
        while (j < n && /[0-9.]/.test(src[j])) j++;
        out += '<span class="tk-num">' + esc(src.slice(i, j)) + "</span>";
        i = j;
      } else if ("∀∃λ¬→↔∧∨≤≥≠∈∉⊆∑∏∫×⟨⟩←↦⁻¹".indexOf(c) >= 0) {
        out += (c === "∀" || c === "∃" || c === "λ") ? '<span class="tk-kw">' + c + "</span>" : '<span class="tk-sym">' + esc(c) + "</span>";
        i++;
      } else if (c === ":" && src[i + 1] === "=") {
        out += '<span class="tk-sym">:=</span>';
        i += 2;
      } else {
        out += esc(c);
        i++;
      }
    }
    return out;
  };

  BR.codeBlock = function (text, opts) {
    opts = opts || {};
    const src = String(text || "").replace(/\s+$/, "");
    const lines = BR.highlightLean(src).split("\n");
    const code = h("code", { class: "no-math", html: lines.map((l) => '<span class="ln">' + (l || " ") + "</span>").join("") });
    const longCode = opts.collapse && src.split("\n").length > 18;
    const box = h("div", { class: "code" + (opts.inline ? " inline" : "") + (longCode ? " collapsed" : "") }, [
      opts.filename !== false ? h("div", { class: "code-head" }, [
        h("span", { class: "fname", text: opts.filename || "Lean 4" }),
        opts.extra || null,
        BR.copyBtn(src),
      ]) : null,
      h("pre", { class: "no-math" }, code),
    ]);
    if (longCode) {
      const more = h("button", { class: "code-more", type: "button", text: t("code.expand", { n: src.split("\n").length }) });
      more.addEventListener("click", () => {
        const collapsed = box.classList.toggle("collapsed");
        more.textContent = collapsed ? t("code.expand", { n: src.split("\n").length }) : t("code.collapse");
      });
      box.appendChild(more);
    }
    return box;
  };

  BR.tabs = function (items, onSelect, initial) {
    const bar = h("div", { class: "tabs", role: "tablist" });
    const buttons = items.map((item) => {
      const btn = h("button", { class: "tab", type: "button", role: "tab", "aria-selected": "false" }, [
        item.label,
        item.count != null ? h("span", { class: "count", text: BR.fmt(item.count) }) : null,
      ]);
      btn.addEventListener("click", () => select(item.key));
      btn.addEventListener("keydown", (ev) => {
        const idx = items.indexOf(item);
        if (ev.key === "ArrowRight" || ev.key === "ArrowLeft") {
          ev.preventDefault();
          const next = items[(idx + (ev.key === "ArrowRight" ? 1 : items.length - 1)) % items.length];
          select(next.key);
          buttons[items.indexOf(next)].focus();
        }
      });
      bar.appendChild(btn);
      return btn;
    });
    function select(key) {
      items.forEach((item, i) => {
        buttons[i].setAttribute("aria-selected", String(item.key === key));
        buttons[i].tabIndex = item.key === key ? 0 : -1;
      });
      onSelect(key);
    }
    bar.select = select;
    setTimeout(() => select(initial || items[0].key), 0);
    return bar;
  };

  BR.empty = (title, text, compact) => h("div", { class: "empty" + (compact ? " compact" : "") }, [
    h("span", { class: "empty-mark", "aria-hidden": "true" }),
    title ? h("p", { class: "e-title", text: title }) : null,
    text ? h("p", { class: "e-text", text: text }) : null,
  ]);
  BR.offline = () => h("div", { class: "offline" }, [h("span", { class: "live-dot off", "aria-hidden": "true" }), h("span", { text: t("live.offline") })]);

  BR.skeleton = function (kind) {
    const sk = (cls, w) => h("div", { class: "sk " + cls, style: w ? "width:" + w : null });
    if (kind === "problem") {
      return h("div", { class: "skel", "aria-hidden": "true" }, [
        h("div", { style: "padding-top:40px" }, sk("sk-line", "180px")),
        h("div", { style: "margin-top:40px" }, sk("sk-title", "64%")),
        h("div", { style: "margin-top:20px;display:flex;gap:8px" }, [sk("sk-line", "80px"), sk("sk-line", "110px"), sk("sk-line", "90px")]),
        h("div", { style: "margin-top:40px" }, sk("sk-block")),
        h("div", { style: "margin-top:40px;display:grid;gap:12px" }, [sk("sk-line", "92%"), sk("sk-line", "86%"), sk("sk-line", "74%"), sk("sk-line", "88%")]),
      ]);
    }
    return h("div", { class: "skel", "aria-hidden": "true" }, [
      h("div", { style: "padding-top:64px" }, sk("sk-line", "140px")),
      h("div", { style: "margin-top:18px" }, sk("sk-title")),
      h("div", { style: "margin-top:48px;display:grid;gap:12px" }, [sk("sk-block"), sk("sk-block"), sk("sk-block")]),
    ]);
  };

  BR.statusBar = function (f) {
    const seg = (n, cls) => (n ? h("i", { class: cls, style: "flex-grow:" + n }) : null);
    const other = Math.max(0, (f.total || 0) - (f.open || 0) - (f.partial || 0) - (f.solved || 0) - (f.known || 0));
    return h("span", { class: "sbar", "aria-hidden": "true" }, [seg(f.open, "s-open"), seg(f.partial, "s-partial"), seg(f.solved, "s-solved"), seg(f.known, "s-known"), seg(other, "s-other")]);
  };

  BR.statusLegend = function (keys) {
    return h("div", { class: "legend" }, keys.map((k) => h("span", null, [h("i", { style: "background:var(--st-" + k + ")" }), t("status." + k)])));
  };

  BR.initial = (s) => (String(s || "?").replace(/[^A-Za-z0-9]/g, "")[0] || "?").toUpperCase();
  BR.author = function (a, orgNames) {
    const handle = typeof a === "string" ? a : (a && a.handle) || "";
    const orgs = (a && a.affiliations) || [];
    const org = orgs.length ? (orgNames && orgNames[orgs[0]]) || orgs[0] : "";
    return h("a", { class: "author", href: "#/a/" + encodeURIComponent(handle) }, [
      h("span", { class: "av", text: BR.initial(handle) }),
      handle,
      org ? h("span", { class: "org", text: "· " + org }) : null,
    ]);
  };

  BR.host = (url) => { try { return new URL(url).hostname.replace(/^www\./, ""); } catch (e) { return ""; } };

  /* ------------------------------------------------------------ tooltip */
  BR.initTooltips = function () {
    const tip = document.getElementById("tip");
    if (!tip) return;
    let current = null;
    function place(target) {
      const r = target.getBoundingClientRect();
      tip.hidden = false;
      const tw = tip.offsetWidth;
      const th = tip.offsetHeight;
      let x = r.left + r.width / 2 - tw / 2;
      x = Math.max(8, Math.min(window.innerWidth - tw - 8, x));
      let y = r.top - th - 8;
      if (y < 72) y = r.bottom + 8;
      tip.style.left = x + "px";
      tip.style.top = y + "px";
      requestAnimationFrame(() => tip.classList.add("show"));
    }
    function show(target) {
      current = target;
      if (target._tip) { tip.textContent = ""; tip.appendChild(target._tip()); } else tip.textContent = target.getAttribute("data-tip");
      place(target);
    }
    function hide() { current = null; tip.classList.remove("show"); tip.hidden = true; }
    document.addEventListener("mouseover", (ev) => {
      const target = ev.target.closest && ev.target.closest("[data-tip]");
      if (target && target !== current) show(target);
      else if (!target && current) hide();
    });
    document.addEventListener("focusin", (ev) => {
      const target = ev.target.closest && ev.target.closest("[data-tip]");
      if (target) show(target); else if (current) hide();
    });
    window.addEventListener("scroll", () => { if (current) hide(); }, { passive: true });
  };
})();
