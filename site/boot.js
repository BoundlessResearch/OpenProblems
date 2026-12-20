/* Boundless Research: pre-paint theme and language (external file: the desk CSP forbids inline scripts). */
(function () {
  "use strict";
  var root = document.documentElement;
  var params = new URLSearchParams(location.search);
  var theme = params.get("theme");
  if (theme !== "dark" && theme !== "light") {
    try { theme = localStorage.getItem("br.theme"); } catch (e) { theme = null; }
  }
  if (theme !== "dark" && theme !== "light") {
    theme = window.matchMedia && window.matchMedia("(prefers-color-scheme: light)").matches ? "light" : "dark";
  }
  root.dataset.theme = theme;
  var lang = params.get("lang");
  if (lang !== "zh" && lang !== "en") {
    try { lang = localStorage.getItem("br.lang"); } catch (e) { lang = null; }
  }
  if (lang !== "zh" && lang !== "en") {
    lang = (navigator.language || "en").toLowerCase().indexOf("zh") === 0 ? "zh" : "en";
  }
  root.lang = "en"; /* zh locale currently renders English text (no localised content) */
  root.dataset.lang = lang;
})();
