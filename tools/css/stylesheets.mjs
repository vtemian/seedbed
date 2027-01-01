import { readFileSync } from "node:fs";

export const style = readFileSync("crates/seedbed_css/resources/style.css", "utf8");
const normalize = new URL("./node_modules/modern-normalize/modern-normalize.css", import.meta.url);

export function* fixtures() {
  yield ["empty", ""];
  yield ["style", style];
  yield ["animation", "@keyframes élève { from, 20% { opacity: .25 } to { opacity: 1 } }"];
  yield ["font", '@font-face{font-family:"文";src:url(./a.woff2) format("woff2")}'];
  yield ["support", "@supports (display:grid){a:is(b,c){--v:1{a:b}2;display:grid!important}}"];
  yield ["priority", "a{ --a:;b:foo(!important);c:red !/**/IMPORTANT ; d: var(--a, [1]) }"];
  yield ["comments", "/*! é */\r\n.a /* 🌱 */ { color: red /* space */; }\n"];
  yield ["modern-normalize", readFileSync(normalize, "utf8")];
}

export function* generated() {
  const declarations = [
    "color:#0005", "--data: [a;b] {x:y} z", 'content:"};🍃"', "background:url(img.svg#f)",
    "width:calc(10px + var(--w, 2%))", "grid-template-columns: [x] repeat(2, 1fr)",
  ];
  const wrappers = ["", "@layer reset", "@supports (grid-area: auto)", "@media (width > 30em)"];
  for (const selector of ["*", ".α > b:hover", "#a, [data-v=';']", "a:is(.x,:not(b))::before"]) {
    for (const declaration of declarations) {
      for (const priority of ["", " !important;"]) {
        const rule = selector + "{" + declaration + priority + "}";
        for (const wrapper of wrappers) {
          const css = wrapper ? wrapper + "{" + rule + "}" : rule;
          yield [css, css];
        }
      }
    }
  }
}
