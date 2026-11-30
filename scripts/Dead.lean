import TreeHardy

/-! Lists the source-level declarations under `TreeLean` that the statements in
`TreeHardy` do not depend on. Run with `lake env lean scripts/Dead.lean > dead.tsv`. -/

open Lean Elab Command

private partial def usedClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots.toList
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        -- members of the same mutual block are kept together
        let siblings : List Name := match ci with
          | .defnInfo v => v.all
          | .thmInfo v => v.all
          | .opaqueInfo v => v.all
          | .inductInfo v => v.all
          | _ => []
        for m in ci.getUsedConstantsAsSet.toList ++ siblings do
          if !seen.contains m then stack := m :: stack
  return seen

run_cmd do
  let env ← getEnv
  let roots := env.constants.fold (init := #[]) fun acc n _ =>
    if (`TreeHardy).isPrefixOf n then acc.push n else acc
  -- extra roots: declarations that share a `mutual` block with a live one
  let extra ← (do
    let t ← IO.FS.readFile "force.txt"
    pure (t.splitOn "\n" |>.filter (· ≠ "") |>.map String.toName)) <|> pure []
  let roots := roots ++ extra.toArray
  let live := usedClosure env roots
  -- an auxiliary constant (no source range of its own) keeps its parents alive
  let mut liveParents : NameSet := {}
  for m in live.toList do
    if (← findDeclarationRanges? m).isNone then
      let mut p := m.getPrefix
      while !p.isAnonymous do
        liveParents := liveParents.insert p
        p := p.getPrefix
  -- declarations with a source range, in modules of the library
  let mut out : Array String := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`TreeLean).isPrefixOf mod do continue
    let some rng ← findDeclarationRanges? n | continue
    -- live if the name or one of its auxiliary children (without own range) is live
    let flag := if live.contains n || liveParents.contains n then "live" else "dead"
    out := out.push s!"{mod}\t{rng.range.pos.line}\t{rng.range.endPos.line}\t{flag}\t{n}"
  IO.println (String.intercalate "\n" out.toList)
