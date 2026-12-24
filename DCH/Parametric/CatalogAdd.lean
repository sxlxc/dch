module

public import DCH.Parametric.CatalogStore

/-! Rank-slot synchronization, report semantics, and work of a complete
catalog insertion, relative to the actual primary insertion. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog

open Kinetic BlockState Tournament ChainTree IntervalTree Cslib.Algorithms.Lean
open scoped Classical

theorem add_on {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (g h : ℕ)
    (s : Store rep d) (p : Point) (ins : Insertion rep d) (run : (s.head.insert hs g p).ret = some ins)
    (correct : s.Valid h) (pos : 0<h)
    (positive : ∀ i ∈ s.head.ranks.flatten, 1 ≤ (s.head.blocks.get i).weight)
    (apart : Apart (primary hs) (s.head.ranks.flatten.map s.head.blocks.get))
    (fresh : p ∉ s.head.live hs) :
    let P := primary hs
    let data := s.head.data
    let work := pushMass g P.weight (fun ks => (group P ks).ret) (P.singleton p).ret data
    let z := s.add hs g h p
    ∃ v, z.ret=some v ∧ v.primary=ins ∧ v.store.head=ins.head ∧ v.store.Valid h ∧
      Represents v.singleton.tree {p} h ∧ v.joins.Forall₂ (Matched h) ins.births ∧
      z.time ≤ 7*(s.head.insert hs g p).time+40*work+(plan g s.head.ranks).first.length+35 := by
  let P := primary hs
  let x := (P.singleton p).ret
  let data := s.head.data
  let sel := plan g s.head.ranks
  let bs := s.head.ranks
  let k := s.head.blocks
  let jn := journal hs g 0 x data
  let phy := readJournal hs g 0 k x bs
  have fromRead := readJournal_ok hs g 0 k x bs
  have selected : phy.selection=sel := fromRead.1
  have agreed : phy.result.final=jn.final := fromRead.2.1
  have steps : phy.result.steps=jn.steps := fromRead.2.2.1
  have xLines : x.lines={p} := P.leaf_set p
  have xWeight : x.weight=1 := P.leaf_weight p
  have separated : Apart P (x::data.flatten) := by
    refine List.pairwise_cons.mpr ⟨?_,by simpa only [data,Head.data,flatten_rank,Apart,P] using apart⟩
    intro b mb; change Disjoint x.lines b.lines
    rw [xLines,Finset.disjoint_singleton_left]; exact fun mem => fresh ((mem_blockUnion ..).2 ⟨b,mb,mem⟩)
  have srcPos (b) (hb : b ∈ data.flatten) : 1 ≤ P.weight b := by
    change b ∈ (rankData k.get bs).flatten at hb
    rw [flatten_rank] at hb; obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hb; exact positive _ mi
  have geom := (journal_ok hs g 0 x data separated xWeight.ge srcPos).1
  let start := build s.fresh h [p]
  have one := build_ok s.fresh h {p} pos [p] (single_chain p).symm
  let changes := publish h s.chunks start.ret.next start.ret.tree bs jn.steps
  obtain ⟨aligned,repres,cost⟩ := publish_ok hs g 0 h pos s.chunks k start.ret.next start.ret.tree x bs
    (xLines ▸ one.1) (fun i _ => correct i) xWeight.ge positive separated
  dsimp only [phy,k,bs,x,P] at selected
  cases pick : sel.retired++s.head.free with
  | nil =>
    simp [Head.insert,selected,pick] at run
  | cons r free =>
    let allocated := (Layer.putBlock P k sel.retired r phy.result.final)
    let owners := s.head.directory.install sel.retired r p
    let outHead : Head rep d := ⟨sel.finish r,free,allocated.ret,owners.ret⟩
    have inserted : ins = ⟨outHead,s.head.directory.fresh,jn.steps⟩ := by
      simp only [Head.insert,selected,pick] at run
      exact (Option.some.inj run).symm.trans (congrArg (Insertion.mk outHead s.head.directory.fresh) steps)
    subst ins
    let cached := putCatalog s.chunks sel.retired r changes.tree
    let after : Store rep d := ⟨outHead,cached.ret,changes.next⟩
    have valid : after.Valid h := by
      intro i
      change Represents (cached.ret.get i) (allocated.ret.get i).lines h
      rw [(putCatalog_ok ..).1 i,(Layer.putBlock_spec ..).1 i]
      by_cases eq : i=r
      · simp only [eq,ite_true]
        rw [agreed,geom]; exact repres
      · by_cases used : i ∈ sel.retired
        · simp only [eq,used,ite_false,ite_true]; exact empty_rep _
        · simpa only [eq,used,ite_false] using correct i
    let result : Added rep d := ⟨after,⟨outHead,s.head.directory.fresh,jn.steps⟩,start.ret,changes.changes⟩
    have eq : (s.add hs g h p).ret = some result := by simp only [Store.add,run,show plan g s.head.ranks=sel from rfl,pick]; rfl
    refine ⟨result,eq,rfl,rfl,valid,one.1,aligned,?_⟩
    have raw : (s.head.insert hs g p).time = (P.singleton p).time+phy.result.work+allocated.time+owners.time+
        sel.retired.length+sel.levels+4 := by
      simp only [Head.insert,selected,pick]
      rfl
    have coreCost : cached.time=allocated.time := (putCatalog_ok ..).2.trans (Layer.putBlock_spec ..).2.symm
    have large : (d+2)*sel.retired.length ≤ 2*allocated.time := by
      change _ ≤ 2*(Layer.putBlock P k sel.retired r phy.result.final).time
      rw [(Layer.putBlock_spec ..).2]; nlinarith
    change changes.time+40*x.weight ≤ 1+40*pushMass g P.weight _ x data+(d+2)*sel.retired.length at cost
    have seedCost : start.time ≤ 27 := one.2.2.2.2.2
    simp only [Store.add,run,show plan g s.head.ranks=sel from rfl,pick]
    change (s.head.insert hs g p).time+start.time+changes.time+cached.time+2*(sel.retired.length+sel.levels+1)+
      sel.first.length+4 ≤ 7*(s.head.insert hs g p).time+40*pushMass g P.weight _ x data+sel.first.length+35
    omega

end DCH.Parametric.Outer.Catalog
