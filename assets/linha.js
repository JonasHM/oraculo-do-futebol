// Linha do tempo das chances de temporada (Séries A e B 2026). Lê data/timeline.json.
(function () {
  const root = document.body.dataset.root || "";
  const el = id => document.getElementById(id);
  if (!el("tl-chart")) return;
  const METRICS = {
    A: [["titulo", "Título"], ["lib", "Libertadores"], ["sula", "Sul-Americana"], ["z4", "Rebaixamento"]],
    B: [["acesso", "Acesso"], ["playoff", "Playoffs (3º ao 6º)"], ["titulo", "Título"], ["z4", "Rebaixamento"]]
  };
  const SUB = {
    titulo: "Chance de terminar em 1º.",
    lib: "Chance de vaga na Libertadores 2027, contando a cascata de vagas da Copa do Brasil, da Libertadores e da Sul-Americana.",
    sula: "Chance de vaga na Sul-Americana 2027 (os seis primeiros sem vaga na Libertadores, até o 16º).",
    z4: "Chance de terminar entre os quatro últimos.",
    acesso: "Chance de subir: 1º e 2º direto, mais os vencedores dos playoffs (3º x 6º e 4º x 5º).",
    playoff: "Chance de terminar entre o 3º e o 6º e disputar os playoffs."
  };
  const PAL = ["#0F7A4A", "#2F6FB5", "#C99A00", "#C9473A", "#7A4FB0", "#1A9AA6", "#D2691E", "#5E6B64", "#B0367A", "#4E8A1E"];
  const nf = new Intl.NumberFormat("pt-BR", { maximumFractionDigits: 1 });
  const pct = x => x === 0 ? "0%" : x < 0.001 ? "<0,1%" : x > 0.999 && x < 1 ? ">99,9%" : nf.format(x * 100) + "%";
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  let D = null, serie = "A", metric = "titulo", sel = new Set();
  try { const h = new URLSearchParams(location.hash.slice(1)); if (h.get("s") === "B") serie = "B"; if (h.get("m")) metric = h.get("m"); } catch (e) {}

  function relevant(s, m, k) {
    const T = D[s].times;
    return Object.keys(T).map(n => {
      const v = T[n][m], last = v[v.length - 1], mx = Math.max(...v);
      return { n, score: (m === "titulo" || m === "acesso") ? mx + last : (m === "z4" ? mx * 0.5 + last : last * 1.5 + Math.min(mx, 0.9) * 0.5 - (last > 0.995 ? 1 : 0)) };
    }).sort((a, b) => b.score - a.score).slice(0, k).map(o => o.n);
  }
  function pills() {
    el("tl-serie").innerHTML = ["A", "B"].map(s => `<button class="pill" type="button" data-s="${s}" aria-pressed="${s === serie}">Série ${s}</button>`).join("");
    el("tl-metric").innerHTML = METRICS[serie].map(([k, l]) => `<button class="pill" type="button" data-m="${k}" aria-pressed="${k === metric}">${l}</button>`).join("");
  }
  function teams() {
    const T = D[serie].times, names = Object.keys(T).sort((a, b) => a.localeCompare(b, "pt-BR"));
    const order = [...sel];
    el("tl-teams").innerHTML = names.map(n => {
      const on = sel.has(n), c = on ? PAL[order.indexOf(n) % PAL.length] : "transparent";
      const v = T[n][metric]; const last = v[v.length - 1];
      return `<button class="pill" type="button" data-t="${esc(n)}" aria-pressed="false" style="display:inline-flex;align-items:center;gap:6px;${on ? "border-color:" + c + ";" : "opacity:.75;"}"><i style="width:10px;height:10px;border-radius:50%;background:${c};border:1px solid ${on ? c : "var(--line)"}"></i>${esc(n)} <span style="font-family:var(--f-mono);font-weight:500;color:var(--muted)">${pct(last)}</span></button>`;
    }).join("");
  }
  function chart() {
    const S = D[serie], R = S.rodadas, T = S.times, list = [...sel];
    const lab = METRICS[serie].find(x => x[0] === metric)[1];
    el("tl-eyebrow").textContent = `Série ${serie} 2026 · ${lab}`;
    const lead = list.map(n => ({ n, v: T[n][metric][R.length - 1] })).sort((a, b) => b.v - a.v)[0];
    el("tl-h").textContent = lead ? `${lab}: ${lead.n} tem ${pct(lead.v)} após a ${R[R.length - 1]}ª rodada` : `${lab}: escolha clubes abaixo`;
    el("tl-sub").textContent = SUB[metric];
    const W = 760, H = 380, L = 46, Rr = 150, Tp = 14, B = 34, w = W - L - Rr, h = H - Tp - B;
    const x = i => L + i / (R.length - 1) * w, y = v => Tp + h - v * h;
    let g = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(el("tl-h").textContent)}" style="font:12px var(--f-body)">`;
    for (const t of [0, .25, .5, .75, 1]) g += `<line x1="${L}" x2="${L + w}" y1="${y(t)}" y2="${y(t)}" stroke="var(--line)"/><text x="${L - 8}" y="${y(t) + 4}" text-anchor="end" fill="var(--muted)">${t * 100}%</text>`;
    const step = R.length > 30 ? 5 : 4;
    R.forEach((r, i) => { if (r % step === 0 || i === R.length - 1) g += `<text x="${x(i)}" y="${Tp + h + 18}" text-anchor="middle" fill="var(--muted)">${r}</text>`; });
    g += `<text x="${L + w / 2}" y="${H - 2}" text-anchor="middle" fill="var(--muted)">rodada (0 = antes do 1º jogo)</text>`;
    if (serie === "B") g += `<line x1="${x(R.length - 1)}" x2="${x(R.length - 1)}" y1="${Tp}" y2="${Tp + h}" stroke="var(--muted)" stroke-dasharray="3 4"/>`;
    const ends = [];
    list.forEach((n, k) => {
      const v = T[n][metric], c = PAL[k % PAL.length];
      g += `<path d="${v.map((p, i) => (i ? "L" : "M") + x(i).toFixed(1) + "," + y(p).toFixed(1)).join("")}" fill="none" stroke="${c}" stroke-width="2.4" stroke-linejoin="round"/>`;
      g += `<circle cx="${x(R.length - 1)}" cy="${y(v[v.length - 1])}" r="3.5" fill="${c}"/>`;
      ends.push({ n, c, v: v[v.length - 1], yy: y(v[v.length - 1]) });
    });
    ends.sort((a, b) => a.yy - b.yy); for (let i = 1; i < ends.length; i++) if (ends[i].yy - ends[i - 1].yy < 14) ends[i].yy = ends[i - 1].yy + 14;
    const over = ends.length ? ends[ends.length - 1].yy - (Tp + h + 4) : 0; if (over > 0) ends.forEach(e => e.yy -= over);
    ends.forEach(e => g += `<text x="${x(R.length - 1) + 8}" y="${e.yy + 4}" fill="${e.c}" font-weight="600">${esc(e.n)} ${pct(e.v)}</text>`);
    g += `<line id="tl-guide" x1="0" x2="0" y1="${Tp}" y2="${Tp + h}" stroke="var(--ink)" stroke-opacity=".35" visibility="hidden"/><rect id="tl-hit" x="${L}" y="${Tp}" width="${w}" height="${h}" fill="transparent"/></svg>`;
    g += `<div id="tl-tip" class="card" style="position:absolute;pointer-events:none;padding:8px 10px;font-size:12px;display:none;min-width:160px;box-shadow:0 4px 18px rgba(0,0,0,.12)"></div>`;
    el("tl-chart").innerHTML = g;
    const svg = el("tl-chart").querySelector("svg"), tip = el("tl-tip"), guide = el("tl-guide");
    const move = ev => {
      const r = svg.getBoundingClientRect(), sx = (ev.clientX - r.left) / r.width * W;
      const i = Math.max(0, Math.min(R.length - 1, Math.round((sx - L) / w * (R.length - 1))));
      guide.setAttribute("x1", x(i)); guide.setAttribute("x2", x(i)); guide.setAttribute("visibility", "visible");
      const rows = list.map((n, k) => ({ n, c: PAL[k % PAL.length], v: T[n][metric][i] })).sort((a, b) => b.v - a.v);
      tip.innerHTML = `<div class="eyebrow" style="margin-bottom:4px">${R[i] === 0 ? "Antes da 1ª rodada" : "Após a " + R[i] + "ª rodada"}</div>` + rows.map(o => `<div style="display:flex;justify-content:space-between;gap:12px"><span><i style="display:inline-block;width:8px;height:8px;border-radius:50%;background:${o.c};margin-right:6px"></i>${esc(o.n)}</span><b style="font-family:var(--f-mono)">${pct(o.v)}</b></div>`).join("");
      tip.style.display = "block";
      const px = x(i) / W * r.width; tip.style.left = (px > r.width * .6 ? px - tip.offsetWidth - 12 : px + 12) + "px"; tip.style.top = "10px";
    };
    const hit = el("tl-hit");
    hit.addEventListener("mousemove", move); hit.addEventListener("touchstart", e => move(e.touches[0]), { passive: true }); hit.addEventListener("touchmove", e => move(e.touches[0]), { passive: true });
    hit.addEventListener("mouseleave", () => { tip.style.display = "none"; guide.setAttribute("visibility", "hidden"); });
  }
  function movers() {
    const S = D[serie], T = S.times, n = S.rodadas.length - 1, lab = METRICS[serie].find(x => x[0] === metric)[1];
    const k = Math.max(0, n - 5);
    const rows = Object.keys(T).map(t => ({ t, a: T[t][metric][k], b: T[t][metric][n] })).map(o => ({ ...o, d: o.b - o.a })).filter(o => Math.abs(o.d) >= 0.005).sort((p, q) => q.d - p.d);
    el("tl-mov-h").textContent = `${lab}: quem mais subiu e quem mais caiu desde a ${S.rodadas[k]}ª rodada`;
    const pick = rows.length > 8 ? [...rows.slice(0, 4), ...rows.slice(-4)] : rows;
    el("tl-mov").innerHTML = `<thead><tr><th style="text-align:left">Clube</th><th class="num">Após a ${S.rodadas[k]}ª</th><th class="num">Agora</th><th class="num">Variação</th></tr></thead><tbody>` +
      (pick.length ? pick.map(o => `<tr><td style="text-align:left">${esc(o.t)}</td><td class="num">${pct(o.a)}</td><td class="num">${pct(o.b)}</td><td class="num" style="color:${o.d > 0 ? "var(--win)" : "var(--loss)"};font-weight:600">${o.d > 0 ? "+" : "−"}${nf.format(Math.abs(o.d) * 100)} p.p.</td></tr>`).join("") : `<tr><td colspan="4">Nenhuma mudança relevante.</td></tr>`) + "</tbody>";
  }
  function render(resetSel) {
    if (!METRICS[serie].some(m => m[0] === metric)) metric = METRICS[serie][0][0];
    if (resetSel) sel = new Set(relevant(serie, metric, 6));
    pills(); teams(); chart(); movers();
    try { history.replaceState(null, "", "#s=" + serie + "&m=" + metric); } catch (e) {}
  }
  document.addEventListener("click", e => {
    const b = e.target.closest && e.target.closest("button"); if (!b || !D) return;
    if (b.dataset.s) { serie = b.dataset.s; render(true); }
    else if (b.dataset.m) { metric = b.dataset.m; render(true); }
    else if (b.dataset.t) { const n = b.dataset.t; if (sel.has(n)) sel.delete(n); else if (sel.size < 10) sel.add(n); render(false); }
    else if (b.id === "tl-top") render(true);
    else if (b.id === "tl-none") { sel.clear(); render(false); }
  });
  window.addEventListener("hashchange", () => {
    if (!D) return; const h = new URLSearchParams(location.hash.slice(1));
    const s2 = h.get("s") === "B" ? "B" : "A", m2 = h.get("m") || metric;
    if (s2 !== serie || m2 !== metric) { serie = s2; metric = m2; render(true); }
  });
  fetch(root + "data/timeline.json").then(r => { if (!r.ok) throw new Error(r.status); return r.json(); }).then(j => {
    D = j; el("tl-note").textContent = "Método: em cada rodada, a força de cada clube combina a estimativa de pré-temporada com os gols pró e contra já marcados no ano, e o restante do campeonato é simulado 4.000 vezes. As copas entram a partir das semifinais. Na Série B, o último ponto é o fim da 38ª rodada, antes dos playoffs; Vila Nova e Fortaleza venceram os playoffs e subiram com Novorizontino e Juventude. Atualizado em " + j.atualizado + ".";
    render(true);
  }).catch(() => { el("tl-chart").innerHTML = '<p class="note">Não foi possível carregar data/timeline.json. Recarregue a página.</p>'; });
})();
