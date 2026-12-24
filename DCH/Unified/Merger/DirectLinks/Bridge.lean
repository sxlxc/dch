module

public import DCH.Unified.Merger.DirectLinks.Select
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit (source)
open PerturbBridge PointerBridgeSearch

/-- The asymmetric padding means both cursors are always live, even for
a singleton side. The list indices below are used only in the proof. -/
structure Gap (I : Inputs) (side : Bool) (p : Point) (L : List Point)
    (h : Rows 10) (v : ℕ) (ls rs : List ℕ) : Prop where
  chain : Bypass.Paired h (source I side) (ls ++ v :: rs)
  cut : ∃ us vs : List TaggedPoint, 0 < us.length ∧ 0 < vs.length ∧
    source I side = us ++ ⟨p,Seed.label side⟩ :: vs ∧
    source (I.replace side p L) side =
      us ++ L.map (fun q => TaggedPoint.mk q (Seed.label side)) ++ vs ∧ ls.length = us.length

variable {d : Directory} {dir : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
  {h raw g f : Rows 10} {root : ℕ} {xs ys : List Site} {a : Site} {L : List Point}
  {ls rs : List ℕ} {p : Point} {v : ℕ}

theorem View.gap (view : View d dir I loc side h root xs ys)
    (o : Overlay raw h (xs ++ ys)) (lane : Lane raw I side xs)
    (legal : I.Legal) (ma : a ∈ xs) (L : List Point) :
    ∃ chain rest ls rs, h = chain ∪ rest ∧ chain.Disjoint rest ∧
      Gap I side a.point L chain a.node ls rs ∧ Keeps h rest root xs ys := by
  obtain ⟨chain,rest,i,j,k,l,eq,sep,pair,keep⟩ := view.focus o lane
  obtain ⟨pre,post,e⟩ := List.append_of_mem ma
  have cut := view.left.symm
  rw [e,List.map_append,List.map_cons] at cut
  have inc := (BaseChain.of_canonical (legal.side_canonical side)).increasing
  rw [cut] at inc
  have fresh : a.point ∉ pre.map Site.point := fun m =>
    ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self).false
  have after : (I.replace side a.point L).side side = pre.map Site.point ++ L ++ post.map Site.point := by
    rw [Solo.side_after,cut,splice_at _ _ _ _ fresh]
  let outerLayer := if side then Tie.Layer.hidden else Tie.Layer.outer
  let innerLayer := if side then Tie.Layer.gate else Tie.Layer.inner
  let tag := fun (b : Site) => TaggedPoint.mk b.point (Seed.label side)
  refine ⟨chain,rest,i::j::pre.map Site.node,post.map Site.node ++ [k,l],eq,sep,
    ⟨?_,guardPt outerLayer false :: guardPt innerLayer false :: pre.map tag,
     post.map tag ++ [guardPt innerLayer true,guardPt outerLayer true],by simp,by simp,?_,?_,by simp⟩,keep⟩
  · simpa [e,List.append_assoc] using pair
  all_goals cases side <;> simp only [Inputs.side,Bool.false_eq_true,↓reduceIte] at cut after <;>
    simp [source,west,east,wrap,outerLayer,innerLayer,tag,cut,after,Seed.label,List.append_assoc,Function.comp_def]

theorem Gap.node (gap : Gap I side p L h v ls rs) :
    v ∈ h ∧ ∃ r, h.lookup v = some r ∧ r 3 = Search.back ls ∧ r 4 = Search.front rs := by
  obtain ⟨us,vs,lo,hi,eq,_,len⟩ := gap.cut
  obtain ⟨j,st⟩ := gap.chain.stored
  have lt : us.length + 1 < (Search.model (source I side)).length := by
    simp [Search.model,eq,hi]
  have rd := st.nodeRow us.length (by omega)
  have addr : Search.atAddr (ls ++ v::rs) us.length = v := by
    rw [Search.atAddr,List.getElem?_append_right len.le,← len,Nat.sub_self];rfl
  rw [addr] at rd
  have right : rs.length = vs.length := by
    have l := gap.chain.len
    rw [eq] at l
    simp at l;omega
  refine ⟨Finmap.mem_of_lookup_eq_some rd,_,rd,?_,?_⟩
  · rw [Search.last_eq (List.ne_nil_of_length_pos (len.symm ▸ lo))]
    simp only [ptrRow,show us.length ≠ 0 by omega,↓reduceIte]
    simp [Search.atAddr,← len,List.getElem?_append_left (show ls.length-1 < ls.length by omega)]
  rw [Search.first_eq (List.ne_nil_of_length_pos (right.symm ▸ hi))]
  simp [ptrRow,Search.atAddr,← len,List.getElem?_append_right];omega

theorem Gap.run {s : Mem} {ads : List ℕ}
    (gap : Gap I side p L h v ls rs) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (ptr : s.reg 0 = .ptr v) (base : DirStored10 d f (I.points ∪ L.toFinset))
    (packet : Packet10 d f (s.reg 1) L ads) :
    ∃ t k bs, (Link.replaceChain side).Runs s t (25*L.length+27) (s.size+L.length) ∧
      t.reg 9 = s.reg 9 ∧ t.heap = k ∪ f ∧ k.Disjoint f ∧ v ∉ t.heap ∧
      Bypass.Paired k (source (I.replace side p L) side) (ls ++ bs ++ rs) ∧
      bs.length = L.length ∧ (∀ a ∈ bs, a ∉ h) := by
  obtain ⟨_,_,b,a,x,y,l⟩ := gap.cut
  exact Link.replaceChain_runs b a x y gap.chain l heap sep ptr base packet

end DCH.Unified.Merger.DirectLinks
