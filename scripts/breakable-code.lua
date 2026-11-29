-- Pandoc filter: let long inline code (hashes, paths, qualified names) break across lines in LaTeX.
local function esc(s)
  return (s:gsub("[\\{}$&#^_%%~]", function(c)
    if c == "\\" then return "\\textbackslash{}" end
    if c == "~" then return "\\textasciitilde{}" end
    if c == "^" then return "\\textasciicircum{}" end
    return "\\" .. c
  end))
end
function Code(el)
  if not FORMAT:match("latex") then return nil end
  local t = el.text
  local out
  if t:match("^[0-9a-f]+$") and #t >= 16 then
    out = esc(t):gsub("(%x%x%x%x%x%x%x%x)", "%1\\allowbreak{}")
  else
    out = esc(t):gsub("([/%.%-,])", "%1\\allowbreak{}"):gsub("(\\_)", "%1\\allowbreak{}")
  end
  return pandoc.RawInline("latex", "\\texttt{" .. out .. "}")
end
