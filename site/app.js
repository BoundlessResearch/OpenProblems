/* Boundless Research — shell: router, header, command palette, theme and language toggles. */
(function () {
  "use strict";
  const BR = window.BR;
  const { h, t } = BR;
  const V = BR.views;

  /* ------------------------------------------------------------ titles and cleanup */
  // the tab title cannot render KaTeX: "$\\log K$" -> "log K", "$(1-\\gamma)^3$" -> "(1-γ)^3"
  const GREEK = { alpha: "α", beta: "β", gamma: "γ", delta: "δ", Delta: "Δ", epsilon: "ε", varepsilon: "ε", eps: "ε",
    theta: "θ", lambda: "λ", mu: "μ", pi: "π", rho: "ρ", sigma: "σ", tau: "τ", phi: "φ", chi: "χ", omega: "ω", Omega: "Ω", Theta: "Θ" };
  BR.plainText = (s) => String(s || "")
    .replace(/\$([^$]*)\$/g, (_, m) => m
      .replace(/\\(?:mathrm|mathbf|mathcal|operatorname|text|mathbb)\{([^{}]*)\}/g, "$1")
      .replace(/\\([A-Za-z]+)/g, (__, c) => GREEK[c] || c)
      .replace(/[{}]/g, "").replace(/\\,|\\;|\\!/g, " "))
    .replace(/`([^`]*)`/g, "$1").replace(/\s+/g, " ").trim();
  BR.setTitle = function (page) {
    document.title = page ? t("title.pattern", { page: BR.plainText(page) }) : t("title.home");
  };
  let cleanups = [];
  BR.onLeave = (fn) => { if (typeof fn === "function") cleanups.push(fn); };
  function leave() { for (const fn of cleanups) { try { fn(); } catch (e) { /* ignore */ } } cleanups = []; }

  /* ------------------------------------------------------------ router */
  function parseQuery(hash) {
    const i = hash.indexOf("?");
    const out = {};
    if (i >= 0) new URLSearchParams(hash.slice(i + 1)).forEach((v, k) => { out[k] = v; });
    return out;
  }
  const routes = [
    [/^#?\/?(\?.*)?$/, "", (root) => V.home(root)],
    [/^#\/problems(\?.*)?$/, "problems", (root) => V.problems(root, parseQuery(location.hash))],
    [/^#\/p\/([A-Za-z0-9-]+)(?::([A-Za-z-]+))?$/, "problems", (root, m) => V.problem(root, m[1], m[2])],
    [/^#\/fields(\?.*)?$/, "fields", (root) => V.fields(root)],
    [/^#\/live$/, "live", (root) => V.live(root)],
    [/^#\/bounties$/, "bounties", (root) => V.bounties(root)],
    [/^#\/sponsor\/([a-z0-9-]+)$/, "bounties", (root, m) => V.sponsor(root, m[1])],
    [/^#\/board(\?.*)?$/, "board", (root) => V.board(root)],
    [/^#\/map(\?.*)?$/, "map", (root) => V.map(root)],
    [/^#\/calendar$/, "calendar", (root) => V.calendar(root)],
    [/^#\/feed(\?.*)?$/, "feed", (root) => V.feed(root, parseQuery(location.hash))],
    [/^#\/solved(\?.*)?$/, "solved", (root) => V.solved(root, parseQuery(location.hash))],
    [/^#\/settled$/, "settled", (root) => V.settled(root)],
    [/^#\/graveyard$/, "graveyard", (root) => V.graveyard(root)],
    [/^#\/contributors(\?.*)?$/, "contributors", (root) => V.contributors(root, parseQuery(location.hash))],
    [/^#\/a\/([A-Za-z0-9-]+)$/, "contributors", (root, m) => V.contributor(root, m[1])],
    [/^#\/org\/([A-Za-z0-9_.-]+)$/, "contributors", (root, m) => V.org(root, m[1])],
    [/^#\/useful$/, "useful", (root) => V.useful(root)],
    [/^#\/preprints$/, "preprints", (root) => V.preprints(root)],
    [/^#\/papers$/, "preprints", (root) => V.preprints(root)],
    [/^#\/propose$/, "propose", (root) => V.propose(root)],
    [/^#\/formalize(?:\/([A-Za-z0-9-]+))?$/, "problems", (root, m) => V.formalize(root, m[1] || "")],
    [/^#\/join$/, "join", (root) => V.join(root)],
  ];
  let seq = 0;
  let lastPath = null;
  function render() {
    const hash = location.hash || "#/";
    const path = hash.replace(/\?.*$/, "").replace(/:[A-Za-z-]+$/, "");
    const view = document.getElementById("view");
    const my = ++seq;
    closeMenus();
    let route = null, match = null;
    for (const r of routes) { const m = hash.match(r[0]); if (m) { route = r; match = m; break; } }
    // same page with only a query/anchor change from inside the view: keep scroll
    const samePage = path === lastPath;
    lastPath = path;
    leave();
    document.querySelectorAll("[data-nav]").forEach((a) => {
      const on = route && route[1] && a.dataset.nav === route[1];
      a.classList.toggle("active", !!on);
      if (on) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current");
    });
    const moreActive = route && ["map", "calendar", "feed", "settled", "graveyard", "useful", "preprints"].indexOf(route[1]) >= 0;
    document.getElementById("moreBtn").classList.toggle("active", !!moreActive);
    const root = h("div");
    const skeletonTimer = setTimeout(() => {
      if (my !== seq) return;
      view.textContent = "";
      view.appendChild(BR.skeleton(/^#\/p\//.test(hash) ? "problem" : "page"));
    }, 140);
    const done = () => {
      clearTimeout(skeletonTimer);
      if (my !== seq) return;
      view.textContent = "";
      view.appendChild(root);
      view.classList.remove("enter");
      if (!BR.reducedMotion()) { void view.offsetWidth; view.classList.add("enter"); }
      BR.renderMath(root);
      if (!samePage && !/:[A-Za-z-]+$/.test(hash)) window.scrollTo(0, 0);
    };
    if (!route) {
      BR.setTitle(t("notfound.title"));
      root.append(BR.pageHead({ overline: "404", title: t("notfound.title"), lead: t("notfound.text") }), h("a", { class: "btn secondary", href: "#/" }, [t("notfound.home"), BR.icon("arrow")]));
      done();
      return;
    }
    Promise.resolve()
      .then(() => route[2](root, match))
      .then(done)
      .catch((err) => {
        if (window.console) console.error(err);
        root.textContent = "";
        BR.setTitle(t("error.title"));
        root.append(BR.pageHead({ overline: t("error.overline"), title: t("error.title"), lead: t("error.text") }), h("button", { class: "btn secondary", type: "button", onclick: render, text: t("error.retry") }));
        done();
      });
  }
  BR.render = render;

  /* ------------------------------------------------------------ chrome */
  function applyStatic() {
    document.querySelectorAll("[data-i18n]").forEach((n) => { n.textContent = t(n.dataset.i18n); });
    const lb = document.getElementById("langBtn");
    lb.textContent = BR.isZh() ? "EN" : "ZH";
    lb.setAttribute("aria-label", t("a11y.lang"));
    lb.title = t("a11y.lang");
    document.getElementById("langBtn2").textContent = BR.isZh() ? "EN" : "ZH";
    const tb = document.getElementById("themeBtn");
    tb.setAttribute("aria-label", t("a11y.theme"));
    tb.title = t("a11y.theme");
    document.getElementById("menuBtn").setAttribute("aria-label", t("a11y.menu"));
    document.getElementById("searchBtn").setAttribute("aria-label", t("search.trigger"));
    const mac = /Mac|iPhone|iPad/.test(navigator.platform || navigator.userAgent);
    document.getElementById("kbdHint").textContent = mac ? "⌘K" : "Ctrl K";
  }
  function closeMenus() {
    const menu = document.getElementById("moreMenu");
    if (menu && window.matchMedia("(min-width: 1041px)").matches) menu.hidden = true;
    const btn = document.getElementById("moreBtn");
    if (btn) btn.setAttribute("aria-expanded", "false");
    const nav = document.getElementById("nav");
    if (nav && nav.classList.contains("open")) {
      nav.classList.remove("open");
      document.getElementById("menuBtn").setAttribute("aria-expanded", "false");
      document.body.style.overflow = "";
    }
  }
  function updateLiveDot(live) {
    const dot = document.getElementById("navLiveDot");
    if (dot) dot.hidden = !(live && live.agents);
    const ftr = document.getElementById("ftrDesk");
    if (ftr) ftr.textContent = live ? t("footer.deskOn") : (BR.desk.online === false ? t("footer.deskOff") : "");
  }

  /* ------------------------------------------------------------ command palette */
  const PAGES = [
    ["#/problems", "nav.problems"], ["#/fields", "nav.fields"], ["#/live", "nav.live"], ["#/bounties", "nav.bounties"],
    ["#/solved", "nav.solved"], ["#/contributors", "nav.contributors"], ["#/join", "nav.join"], ["#/map", "nav.map"],
    ["#/calendar", "nav.calendar"], ["#/feed", "nav.feed"], ["#/settled", "nav.settled"], ["#/graveyard", "nav.graveyard"],
    ["#/useful", "nav.useful"], ["#/preprints", "nav.preprints"], ["#/propose", "nav.propose"],
  ];
  function norm(s) { return (s || "").normalize("NFD").replace(/[\u0300-\u036f]/g, "").toLowerCase(); }
  function highlight(text, q) {
    const esc = BR.esc(text);
    if (!q) return esc;
    const i = norm(text).indexOf(q);
    if (i < 0) return esc;
    return BR.esc(text.slice(0, i)) + "<mark>" + BR.esc(text.slice(i, i + q.length)) + "</mark>" + BR.esc(text.slice(i + q.length));
  }
  let paletteOpen = false;
  let lastFocus = null;
  async function openPalette(initial) {
    if (paletteOpen) return;
    paletteOpen = true;
    lastFocus = document.activeElement;
    const rootEl = document.getElementById("paletteRoot");
    const input = h("input", { type: "search", placeholder: t("palette.placeholder"), "aria-label": t("palette.placeholder"), autocomplete: "off", spellcheck: "false", role: "combobox", "aria-expanded": "true", "aria-controls": "paletteList", "aria-autocomplete": "list" });
    const list = h("div", { class: "palette-list", id: "paletteList", role: "listbox" });
    const box = h("div", { class: "palette-box", role: "dialog", "aria-modal": "true", "aria-label": t("palette.label") }, [
      h("div", { class: "palette-input" }, [BR.icon("search"), input, h("kbd", { text: "Esc" })]),
      list,
      h("div", { class: "palette-foot" }, [
        h("span", null, [h("kbd", { text: "↑" }), h("kbd", { text: "↓" }), t("palette.move")]),
        h("span", null, [h("kbd", { text: "↵" }), t("palette.open")]),
        h("span", null, [h("kbd", { text: "Esc" }), t("palette.close")]),
      ]),
    ]);
    const overlay = h("div", { class: "palette" }, box);
    overlay.addEventListener("mousedown", (ev) => { if (ev.target === overlay) closePalette(); });
    rootEl.appendChild(overlay);
    document.body.style.overflow = "hidden";
    input.focus();
    if (initial) input.value = initial;

    let index = [];
    let fields = {};
    try { [index, fields] = await Promise.all([BR.indexFull(), BR.fields()]); } catch (e) { /* palette still offers pages */ }
    let items = [];
    let sel = 0;
    function go(href) { closePalette(); if (location.hash === href) BR.render(); else location.hash = href; }
    function build() {
      const q = norm(input.value.trim());
      items = [];
      list.textContent = "";
      const groups = [];
      if (q) {
        const scored = [];
        for (const p of index) {
          const title = norm(p.title), zh = BR.zhContent() ? norm(p.titleZh) : "", key = norm(p.key), id = p.id;
          let s = -1;
          if (title.startsWith(q) || zh.startsWith(q)) s = 100;
          else if (key === q || id === q) s = 95;
          else if (title.indexOf(q) >= 0 || zh.indexOf(q) >= 0) s = 80;
          else if (key.indexOf(q) >= 0 || id.indexOf(q) >= 0) s = 60;
          else if (norm(p.s).indexOf(q) >= 0 || (BR.zhContent() && norm(p.sZh).indexOf(q) >= 0)) s = 30;
          if (s >= 0) scored.push([s + (BR.valueOf(p) || 0), p]);
        }
        scored.sort((a, b) => b[0] - a[0]);
        const probs = scored.slice(0, 8).map(([, p]) => ({
          href: "#/p/" + p.id, icon: "doc", title: BR.titleOf(p), sub: [p.key, BR.fieldName(fields, p.field)].filter(Boolean).join(" · "), q, status: p.status,
        }));
        const pages = PAGES.filter(([, key]) => norm(t(key)).indexOf(q) >= 0).map(([href, key]) => ({ href, icon: "hash", title: t(key), sub: href.slice(1), q }));
        if (probs.length) groups.push([t("palette.problems", { n: BR.fmt(scored.length) }), probs]);
        if (pages.length) groups.push([t("palette.pages"), pages]);
        groups.push([null, [{ href: "#/problems?q=" + encodeURIComponent(input.value.trim()), icon: "search", title: t("palette.searchAll", { q: input.value.trim() }), sub: t("palette.searchAllSub") }]]);
      } else {
        const val = (p) => BR.valueOf(p) || 0;
        const top = index.filter((p) => p.status === "open" && p.lean !== "unstated").sort((a, b) => val(b) - val(a)).slice(0, 4)
          .map((p) => ({ href: "#/p/" + p.id, icon: "doc", title: BR.titleOf(p), sub: [p.key, BR.fieldName(fields, p.field)].filter(Boolean).join(" · "), status: p.status }));
        if (top.length) groups.push([t("palette.suggested"), top]);
        groups.push([t("palette.pages"), PAGES.slice(0, 8).map(([href, key]) => ({ href, icon: "hash", title: t(key), sub: href.slice(1) }))]);
      }
      for (const [label, rows] of groups) {
        if (label) list.appendChild(h("div", { class: "palette-group overline", text: label }));
        for (const it of rows) {
          const idx = items.length;
          const node = h("div", { class: "palette-item", role: "option", id: "pi-" + idx, "aria-selected": "false" }, [
            h("span", { class: "pi-icon" }, BR.icon(it.icon)),
            h("span", { class: "pi-main" }, [h("span", { class: "pi-title", html: highlight(it.title, it.q) }), it.sub ? h("span", { class: "pi-sub", text: it.sub }) : null]),
            it.status ? BR.statusPill(it.status) : null,
          ]);
          node.addEventListener("mousemove", () => { if (sel !== idx) select(idx); });
          node.addEventListener("click", () => go(it.href));
          items.push(Object.assign({ node }, it));
          list.appendChild(node);
        }
      }
      if (!items.length) list.appendChild(h("div", { class: "palette-empty", text: t("palette.empty") }));
      select(0);
    }
    function select(i) {
      if (!items.length) return;
      sel = (i + items.length) % items.length;
      items.forEach((it, k) => it.node.setAttribute("aria-selected", String(k === sel)));
      input.setAttribute("aria-activedescendant", "pi-" + sel);
      const n = items[sel].node;
      const lt = list.scrollTop, lh = list.clientHeight, nt = n.offsetTop, nh = n.offsetHeight;
      if (nt < lt) list.scrollTop = nt - 8; else if (nt + nh > lt + lh) list.scrollTop = nt + nh - lh + 8;
    }
    input.addEventListener("input", build);
    input.addEventListener("keydown", (ev) => {
      if (ev.key === "ArrowDown") { ev.preventDefault(); select(sel + 1); }
      else if (ev.key === "ArrowUp") { ev.preventDefault(); select(sel - 1); }
      else if (ev.key === "Enter") { ev.preventDefault(); if (items[sel]) go(items[sel].href); }
      else if (ev.key === "Escape") { ev.preventDefault(); closePalette(); }
      else if (ev.key === "Tab") { ev.preventDefault(); select(sel + (ev.shiftKey ? -1 : 1)); }
    });
    build();
  }
  function closePalette() {
    if (!paletteOpen) return;
    paletteOpen = false;
    document.getElementById("paletteRoot").textContent = "";
    document.body.style.overflow = "";
    if (lastFocus && lastFocus.focus) lastFocus.focus();
  }
  BR.openPalette = openPalette;

  /* ------------------------------------------------------------ init */
  function init() {
    BR.setLang(BR.lang());
    applyStatic();
    BR.initTooltips();
    document.getElementById("langBtn2").addEventListener("click", () => document.getElementById("langBtn").click());
    document.getElementById("themeBtn2").addEventListener("click", () => document.getElementById("themeBtn").click());
    document.getElementById("langBtn").addEventListener("click", () => {
      BR.setLang(BR.isZh() ? "en" : "zh");
      applyStatic();
      updateLiveDot(BR.desk.live);
      lastPath = null;
      const y = window.scrollY;
      render();
      setTimeout(() => window.scrollTo(0, y), 0);
    });
    document.getElementById("themeBtn").addEventListener("click", () => BR.setTheme(BR.theme() === "dark" ? "light" : "dark"));
    document.getElementById("searchBtn").addEventListener("click", () => openPalette());
    const moreBtn = document.getElementById("moreBtn");
    const moreMenu = document.getElementById("moreMenu");
    moreBtn.addEventListener("click", (ev) => {
      ev.stopPropagation();
      const open = moreMenu.hidden;
      moreMenu.hidden = !open;
      moreBtn.setAttribute("aria-expanded", String(open));
      if (open) { const first = moreMenu.querySelector("a"); if (first && ev.detail === 0) first.focus(); }
    });
    moreMenu.addEventListener("keydown", (ev) => {
      const links = Array.from(moreMenu.querySelectorAll("a"));
      const i = links.indexOf(document.activeElement);
      if (ev.key === "ArrowDown") { ev.preventDefault(); links[(i + 1) % links.length].focus(); }
      else if (ev.key === "ArrowUp") { ev.preventDefault(); links[(i - 1 + links.length) % links.length].focus(); }
      else if (ev.key === "Escape") { moreMenu.hidden = true; moreBtn.setAttribute("aria-expanded", "false"); moreBtn.focus(); }
    });
    document.addEventListener("click", (ev) => {
      if (!moreMenu.hidden && !ev.target.closest(".more") && window.matchMedia("(min-width: 1041px)").matches) { moreMenu.hidden = true; moreBtn.setAttribute("aria-expanded", "false"); }
    });
    const menuBtn = document.getElementById("menuBtn");
    menuBtn.addEventListener("click", () => {
      const nav = document.getElementById("nav");
      const open = nav.classList.toggle("open");
      menuBtn.setAttribute("aria-expanded", String(open));
      document.body.style.overflow = open ? "hidden" : "";
    });
    document.addEventListener("keydown", (ev) => {
      if ((ev.key === "k" || ev.key === "K") && (ev.metaKey || ev.ctrlKey)) { ev.preventDefault(); paletteOpen ? closePalette() : openPalette(); return; }
      if (ev.key === "/" && !paletteOpen && !/^(INPUT|TEXTAREA|SELECT)$/.test((document.activeElement || {}).tagName || "")) { ev.preventDefault(); openPalette(); }
      if (ev.key === "Escape") closeMenus();
    });
    document.addEventListener("br:live", (ev) => updateLiveDot(ev.detail));
    window.addEventListener("hashchange", render);
    if (window.matchMedia) {
      const mq = window.matchMedia("(prefers-color-scheme: light)");
      const onChange = () => { let stored = null; try { stored = localStorage.getItem("br.theme"); } catch (e) { /* ignore */ } if (!stored) { document.documentElement.dataset.theme = mq.matches ? "light" : "dark"; document.dispatchEvent(new CustomEvent("br:theme")); } };
      if (mq.addEventListener) mq.addEventListener("change", onChange);
    }
    render();
    BR.live();
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init); else init();
})();
