module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Compressed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Conditions
import Mathlib.Tactic

/-! Each logical lane is a simple list. Adjacent marked vertices can have
different owners when cuts retain support from deleted points. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

structure Rows (x : Data) (root : ℕ) (h : Heap) : Prop where
  unique : (x.all.map Loc.addr).Nodup
  free : root ∉ x.all.map Loc.addr
  header : h.lookup root = some (headerRow x)
  cell : ∀ d pre v tail, x.lane d = pre ++ v::tail →
    ∃ row, h.lookup v.addr = some row ∧ row 1 = front (tail.map Loc.addr) ∧
      row 7 = optPtr v.shortcut
  side : ∀ d v, v ∈ x.lane d → v.side = d

theorem Rows.frame (a : Rows x root h) (sp : Split g h f) : Rows x root g := by
  refine ⟨a.unique,a.free,sp.read a.header,?_,a.side⟩
  intro d pre v tail e
  obtain ⟨_,rd,t⟩ := a.cell d pre v tail e
  exact ⟨_,sp.read rd,t⟩

theorem consecutive_mark (lay : HistoricalLayout x root I K u h)
    (ends : Chords x d) (adj : Bridge.Consecutive (x.lane d) l r)
    (one : l.shortcut ≠ none) (two : r.shortcut ≠ none) : l.shortcut = r.shortcut := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨τ,sep,cert,pad⟩ := ((SpacedCuts.of_chords lay ends).and
    (lay.logical.cert.and (TieBookWrapper.padded lay.logical.legal K))).exists
  have dir := cert.directions d
  let T := ((painted τ I K).side d).toFinset
  have chain := dir.source.trans (pad.legal.side_canonical d)
  have edge := adj.eval chain
  have own (v) (m : v ∈ x.lane d) (yes : v.shortcut ≠ none) :
      ∃ c ∈ x.cuts d, v.shortcut = some c.addr ∧ ∃ k,
        c.symbolic.evalOption τ = some k ∧ k ∈ x.family τ d ∧
        k.height (v.eval τ).1 < (v.eval τ).2 := by
    obtain ⟨i,eq⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr yes)
    have hit := live.graph.shortcut _ (inAll m) i eq
    rw [DisjointCoreFront.lane_side live.graph m] at hit
    obtain ⟨_,mc,rfl⟩ := List.mem_map.mp hit
    obtain ⟨k,ev,high⟩ := (dir.owners v m _ mc).mp eq
    exact ⟨_,mc,eq,k,ev,List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩),high⟩
  obtain ⟨c,mc,le,k,ev,mk,lh⟩ := own l adj.mem.1 one
  obtain ⟨_,_,_,z,_,mz,rh⟩ := own r adj.mem.2 two
  by_cases eq : k = z
  · subst z
    exact le.trans ((dir.owners r adj.mem.2 c mc).mpr ⟨_,ev,rh⟩).symm
  obtain ⟨q,mq,_,⟨lo,hi⟩,_⟩ := sep k mk z mz eq _ edge.1.1 _ edge.2.1.1 edge.2.2.1 lh rh (l.eval τ)
  have vert : q ∈ upperVertices T := by
    rw [←mem_upperChain,←pad.legal.side_canonical]
    exact List.mem_toFinset.mp mq
  exact (hi.not_ge (edge.2.2.2 q vert lo)).elim

theorem bare (lay : HistoricalLayout x root I K u h) : Rows x root h := by
  obtain ⟨_,_,_,live,ov⟩ := lay.physical
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append,List.mem_append,not_or] at nd
  refine ⟨nd.2.1.1.1.1,nd.1.1.1.1.1,lay.header,?_,fun _ _ m => DisjointCoreFront.lane_side live.graph m⟩
  intro d pre v tail e
  have lt : pre.length < (x.lane d).length := by simp [e]
  have at_ : (x.lane d)[pre.length] = v := by simp [e]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [at_] at lk
  have mv : v ∈ x.all := inAll (b:=d) (by simp [e])
  have rd := Extract.loc_read live ov mv (live.placed.loc v (List.mem_toFinset.mpr mv) _ lk)
  refine ⟨_,rd,?_,rfl⟩
  change DisjointCore.next ((x.lane d).map Loc.addr) pre.length = _
  rw [e,List.map_append,DisjointCore.next,front,List.getElem?_append_right (by simp)]
  simp [List.head?_eq_getElem?]

theorem of_layout (lay : HistoricalLayout x root I K u h)
    (_ends : TaggedCuts x) : Rows x root h := bare lay

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
