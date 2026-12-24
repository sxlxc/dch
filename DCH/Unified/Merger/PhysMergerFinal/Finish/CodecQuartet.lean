module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecProtected
import Mathlib.Tactic

/-! A deep splice preserves all four source vertices and both edges of each bridge divider. -/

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

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

theorem cons_pair :
    Consecutive (v::vs) l r ↔ (l = v ∧ ∃ tail, vs = r::tail) ∨ Consecutive vs l r := by
  constructor
  · rintro ⟨_ | ⟨p,pre⟩,tail,eq⟩
    · have h := List.cons.inj eq
      exact .inl ⟨h.1.symm,tail,h.2⟩
    exact .inr ⟨_,_,(List.cons.inj eq).2⟩
  rintro (⟨rfl,tail,rfl⟩|⟨pre,tail,rfl⟩)
  · exact ⟨[],tail,rfl⟩
  exact ⟨v::pre,tail,rfl⟩

theorem appended_pair (pre : List Loc) (m : Consecutive xs l r) :
    Consecutive (pre ++ xs) l r := by
  obtain ⟨a,b,rfl⟩ := m
  exact ⟨pre++a,b,(List.append_assoc ..).symm⟩

theorem splice_pair (vs : List Loc)
    (pair : Consecutive (pre ++ lo :: v :: hi :: tail) l r) :
    Consecutive ((pre ++ [lo]) ++ vs ++ hi :: tail) l r ∨
      (l = lo ∧ r = v) ∨ (l = v ∧ r = hi) := by
  induction pre with
  | nil =>
    rcases cons_pair.mp pair with ⟨h,_,eq⟩|m
    · exact .inr (.inl ⟨h,(List.cons.inj eq).1.symm⟩)
    rcases cons_pair.mp m with ⟨h,_,eq⟩|m
    · exact .inr (.inr ⟨h,(List.cons.inj eq).1.symm⟩)
    exact .inl (appended_pair _ m)
  | cons p pre ih =>
    rw [List.cons_append,cons_pair] at pair
    rw [List.cons_append,List.cons_append,List.cons_append,cons_pair]
    rcases pair with ⟨rfl,t,h⟩|m
    · left;left;refine ⟨rfl,?_⟩
      cases pre <;> simp at h ⊢ <;> tauto
    exact (ih m).imp_left Or.inr

structure Quartet (x : Data) (o : OwnerRec) (l r : Loc) : Prop where
  left : Consecutive (x.lane o.left.side) o.leftSrc l
  right : Consecutive (x.lane (!o.left.side)) r o.rightSrc

theorem pick_quartet (lay : HistoricalLayout x root I K u h)
    (m : o ∈ DisjointCoreFront.owners x) : ∃ l r, Quartet x o l r := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨τ,pad,c,_⟩ := lay.logical.geometry.exists
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp m
  obtain ⟨d,site⟩ : ∃ d, z ∈ x.archive d := by
    rcases List.mem_append.mp mz with n|n
    · exact ⟨false,n⟩
    exact ⟨true,n⟩
  have side : o.left.side = d := ((c.directions d).crossings _ site o own).2.1
  obtain ⟨_,_,mem⟩ := owner_access live.graph mz own
  obtain ⟨_,⟨e,f,_,_,src,dst⟩,_⟩ := owner_crossing c site own
  obtain ⟨a,l,left,al,_⟩ := from_adjacent ((c.directions d).source.trans
    (pad.legal.side_canonical _)) e.edge
  obtain ⟨r,b,right,_,br⟩ := from_adjacent ((c.directions (!d)).source.trans
    (pad.legal.side_canonical _)) f.edge
  have eq : a = o.leftSrc := List.inj_on_of_nodup_map (eval_simple pad c)
    (inAll left.mem.1) (mem false) (al.trans src.symm)
  have eq' : b = o.rightSrc := List.inj_on_of_nodup_map (eval_simple pad c)
    (inAll right.mem.2) (mem true) (br.trans dst.symm)
  subst a b d
  exact ⟨l,r,left,right⟩

theorem Inside.quartet (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (model : Forecast x y I J K G b false a lo hi pkt vs)
    (m : o ∈ DisjointCoreFront.owners x) (old : Quartet x o l r) :
    Quartet y o l r := by
  obtain ⟨pre,tail,before,after⟩ := model.span
  have change {d v z} (pair : Consecutive (x.lane d) v z)
      (off : (v ≠ lo ∧ v ≠ a.pivot) ∨ (z ≠ a.pivot ∧ z ≠ hi)) :
      Consecutive (y.lane d) v z := by
    by_cases side : d = b
    · subst d
      rw [before] at pair
      rw [after];exact (splice_pair vs pair).resolve_right (by tauto)
    rw [show d = !b by cases d <;> cases b <;> first | rfl | contradiction,model.other]
    rwa [show (!b) = d by cases d <;> cases b <;> first | rfl | contradiction]
  obtain ⟨⟨a,b⟩,c,d⟩ := w.sources m
  exact ⟨change old.left (.inl ⟨a,c⟩),change old.right (.inr ⟨b,d⟩)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
