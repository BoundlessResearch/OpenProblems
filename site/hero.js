/* Boundless Research — hero visual: two drifting wireframe bounds with the open gap Δ between them.
   2D canvas projection; pauses off-screen and in hidden tabs; a single static frame under reduced motion. */
(function () {
  "use strict";
  const BR = (window.BR = window.BR || {});

  const PALETTE = {
    dark: { upper: [169, 155, 255], lower: [116, 222, 189], gap: "#ffd27a", dust: [236, 235, 246], label: "rgba(156,153,179,.75)", alpha: 0.55 },
    light: { upper: [91, 71, 214], lower: [31, 138, 110], gap: "#b7791f", dust: [91, 71, 214], label: "rgba(91,88,115,.8)", alpha: 0.42 },
  };
  const NX = 30;
  const NY = 16;
  const PERIOD = 12000;
  const TAU = Math.PI * 2;
  const MARK_X = 0.38;
  const MARK_Y = 0.05;

  function bump(x, y) { return Math.exp(-((x - MARK_X) * (x - MARK_X)) / 0.22 - ((y - MARK_Y) * (y - MARK_Y)) / 0.5); }
  function upperZ(x, y, ph) {
    return 0.5 + 0.085 * Math.sin(1.7 * x + ph) + 0.05 * Math.cos(2.4 * y - 0.7 * ph) + 0.035 * Math.sin(2.2 * (x + y) + 1.3 * ph) - 0.2 * bump(x, y) * (0.82 + 0.18 * Math.sin(ph));
  }
  function lowerZ(x, y, ph) {
    return -0.5 + 0.075 * Math.sin(1.4 * x - ph + 0.8) + 0.05 * Math.cos(2.1 * y + 0.6 * ph) + 0.03 * Math.cos(2.6 * (x - y) - ph) + 0.2 * bump(x, y) * (0.82 + 0.18 * Math.cos(ph + 0.6));
  }

  BR.mountHero = function (container, labels) {
    const canvas = document.createElement("canvas");
    canvas.setAttribute("aria-hidden", "true");
    container.appendChild(canvas);
    const ctx = canvas.getContext("2d");
    if (!ctx) return () => {};
    let w = 0, hgt = 0, dpr = 1;
    let raf = 0;
    let visible = true;
    let running = false;
    let t0 = performance.now();
    const reduced = BR.reducedMotion();
    const rnd = (function (seed) { return () => { seed = (seed * 16807) % 2147483647; return (seed - 1) / 2147483646; }; })(7);
    const dust = Array.from({ length: 46 }, () => ({ x: rnd() * 2.4 - 1.2, y: rnd() * 1.4 - 0.7, z: rnd() * 0.8 - 0.4, s: 0.4 + rnd() * 0.9, v: 0.012 + rnd() * 0.02, a: 0.18 + rnd() * 0.4 }));

    function resize() {
      const r = container.getBoundingClientRect();
      dpr = Math.min(2, window.devicePixelRatio || 1);
      w = Math.max(1, r.width);
      hgt = Math.max(1, r.height);
      canvas.width = Math.round(w * dpr);
      canvas.height = Math.round(hgt * dpr);
      canvas.style.width = w + "px";
      canvas.style.height = hgt + "px";
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      if (!running) draw(reduced ? 2600 : performance.now() - t0);
    }

    function projector(time) {
      const yaw = -0.62 + 0.08 * Math.sin((time / PERIOD) * TAU * 0.5);
      const pitch = 0.42;
      const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
      const scale = Math.min(w * 0.44, hgt * 0.64);
      const cx = w * 0.58, cyy = hgt * 0.52;
      const f = 3.2;
      return function (x, y, z) {
        const X = x * 1.25, Y = z * 0.62, Z = y * 1.0;
        const x1 = X * cy - Z * sy;
        const z1 = X * sy + Z * cy;
        const y2 = Y * cp - z1 * sp;
        const z2 = Y * sp + z1 * cp;
        const s = f / (f + z2);
        return [cx + x1 * s * scale, cyy - y2 * s * scale, z2];
      };
    }

    function rgba(c, a) { return "rgba(" + c[0] + "," + c[1] + "," + c[2] + "," + a.toFixed(3) + ")"; }

    function mesh(P, fn, ph, color, alpha) {
      const pts = [];
      for (let j = 0; j < NY; j++) {
        const row = [];
        const y = -0.6 + (1.2 * j) / (NY - 1);
        for (let i = 0; i < NX; i++) {
          const x = -1 + (2 * i) / (NX - 1);
          row.push(P(x, y, fn(x, y, ph)));
        }
        pts.push(row);
      }
      ctx.lineWidth = 1;
      for (let j = 0; j < NY; j++) {
        const depth = j / (NY - 1);
        ctx.strokeStyle = rgba(color, alpha * (0.28 + 0.72 * (1 - depth * 0.85)));
        ctx.beginPath();
        for (let i = 0; i < NX; i++) { const p = pts[j][i]; if (i) ctx.lineTo(p[0], p[1]); else ctx.moveTo(p[0], p[1]); }
        ctx.stroke();
      }
      for (let i = 0; i < NX; i++) {
        const edge = Math.min(i, NX - 1 - i) / 4;
        ctx.strokeStyle = rgba(color, alpha * 0.55 * Math.min(1, 0.35 + edge));
        ctx.beginPath();
        for (let j = 0; j < NY; j++) { const p = pts[j][i]; if (j) ctx.lineTo(p[0], p[1]); else ctx.moveTo(p[0], p[1]); }
        ctx.stroke();
      }
      return pts;
    }

    function draw(time) {
      const pal = PALETTE[BR.theme()] || PALETTE.dark;
      const ph = ((time % PERIOD) / PERIOD) * TAU;
      ctx.clearRect(0, 0, w, hgt);
      const P = projector(time);

      // dust between the bounds
      for (const d of dust) {
        const x = ((d.x + time * 0.00001 * d.v * 60 + 1.2) % 2.4) - 1.2;
        const p = P(x, d.y, d.z + 0.04 * Math.sin(ph + d.x * 3));
        ctx.fillStyle = rgba(pal.dust, d.a * 0.5);
        ctx.fillRect(p[0], p[1], d.s, d.s);
      }

      mesh(P, lowerZ, ph, pal.lower, pal.alpha);
      mesh(P, upperZ, ph, pal.upper, pal.alpha);

      // Δ marker and labels only when the mesh is the figure (not as a background)
      if (labels.upper || labels.lower) {
        // Δ marker
        const zu = upperZ(MARK_X, MARK_Y, ph);
        const zl = lowerZ(MARK_X, MARK_Y, ph);
        const a = P(MARK_X, MARK_Y, zu);
        const b = P(MARK_X, MARK_Y, zl);
        ctx.save();
        ctx.strokeStyle = pal.gap;
        ctx.fillStyle = pal.gap;
        ctx.lineWidth = 1.25;
        ctx.setLineDash([4, 4]);
        ctx.beginPath(); ctx.moveTo(a[0], a[1] + 4); ctx.lineTo(b[0], b[1] - 4); ctx.stroke();
        ctx.setLineDash([]);
        ctx.beginPath(); ctx.moveTo(a[0] - 7, a[1]); ctx.lineTo(a[0] + 7, a[1]); ctx.stroke();
        ctx.beginPath(); ctx.moveTo(b[0] - 7, b[1]); ctx.lineTo(b[0] + 7, b[1]); ctx.stroke();
        ctx.beginPath(); ctx.arc(a[0], a[1], 2.2, 0, TAU); ctx.fill();
        ctx.beginPath(); ctx.arc(b[0], b[1], 2.2, 0, TAU); ctx.fill();
        const mx = a[0] + 14, my = (a[1] + b[1]) / 2;
        ctx.font = "500 15px 'JetBrains Mono', ui-monospace, monospace";
        ctx.textBaseline = "middle";
        ctx.fillText("Δ", mx, my - 9);
        ctx.font = "400 11px 'JetBrains Mono', ui-monospace, monospace";
        ctx.globalAlpha = 0.85;
        ctx.fillText((zu - zl).toFixed(3), mx, my + 9);
        ctx.restore();

        // annotations
        ctx.save();
        ctx.font = "500 10.5px 'JetBrains Mono', ui-monospace, monospace";
        ctx.textBaseline = "middle";
        ctx.textAlign = "right";
        ctx.fillStyle = rgba(pal.upper, 0.95);
        drawLabel(labels.upper, a[0] - 14, a[1] - 12);
        ctx.fillStyle = rgba(pal.lower, 0.95);
        drawLabel(labels.lower, b[0] - 14, b[1] + 13);
        ctx.restore();
      }
    }
    function drawLabel(text, x, y) {
      const spaced = text.toUpperCase();
      if ("letterSpacing" in ctx) ctx.letterSpacing = "1.5px";
      ctx.fillText(spaced, x, y);
      if ("letterSpacing" in ctx) ctx.letterSpacing = "0px";
    }

    function frame(now) {
      raf = 0;
      if (!running) return;
      draw(now - t0);
      raf = requestAnimationFrame(frame);
    }
    function start() {
      if (reduced || running || !visible || document.hidden) return;
      running = true;
      raf = requestAnimationFrame(frame);
    }
    function stop() {
      running = false;
      if (raf) cancelAnimationFrame(raf);
      raf = 0;
    }
    const io = "IntersectionObserver" in window ? new IntersectionObserver((entries) => {
      visible = entries[0].isIntersecting;
      if (visible) start(); else stop();
    }) : null;
    if (io) io.observe(container);
    const onVis = () => { if (document.hidden) stop(); else start(); };
    const onTheme = () => { if (!running) draw(reduced ? 2600 : performance.now() - t0); };
    document.addEventListener("visibilitychange", onVis);
    document.addEventListener("br:theme", onTheme);
    const ro = "ResizeObserver" in window ? new ResizeObserver(resize) : null;
    if (ro) ro.observe(container); else window.addEventListener("resize", resize);
    resize();
    if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { if (!running) draw(reduced ? 2600 : performance.now() - t0); });
    start();

    return function unmount() {
      stop();
      if (io) io.disconnect();
      if (ro) ro.disconnect(); else window.removeEventListener("resize", resize);
      document.removeEventListener("visibilitychange", onVis);
      document.removeEventListener("br:theme", onTheme);
    };
  };

  /* static thin two-line motif for narrow screens */
  BR.heroMotif = function () {
    const ns = "http://www.w3.org/2000/svg";
    const svg = document.createElementNS(ns, "svg");
    svg.setAttribute("viewBox", "0 0 360 40");
    svg.setAttribute("preserveAspectRatio", "none");
    svg.setAttribute("class", "hero-motif");
    svg.setAttribute("aria-hidden", "true");
    svg.innerHTML =
      '<path d="M0 22H120V17H240V12H360" fill="none" stroke="var(--upper)" stroke-width="1" stroke-linejoin="round" vector-effect="non-scaling-stroke"/>' +
      '<path d="M0 34H120V29H240V24H360" fill="none" stroke="var(--lower)" stroke-width="1" stroke-linejoin="round" vector-effect="non-scaling-stroke"/>' +
      '<path d="M330 13 V23" stroke="var(--gap)" stroke-width="1" stroke-dasharray="2 2" vector-effect="non-scaling-stroke"/>';
    return svg;
  };
})();
