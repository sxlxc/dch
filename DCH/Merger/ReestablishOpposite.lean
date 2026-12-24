module

public import DCH.Merger.ReestablishHeldCore
public import DCH.Merger.BoundaryNeighbors
import Mathlib.Tactic

/-! A reverse streak stores its surviving cells rather than the original
scan that created them. This allows a later lookup to recover both
boundary splitters after any number of ordinary splits or special joins. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable T}
local notation "End" => SiteEnd T S K
local notation "C" => PointCertificate T S K
local notation "X" => EdgeEquality S T G
local notation "E" => EdgeEquality T S K
local notation "D" => discretize S K

theorem HeldSites.order {p q : End} (s : HeldSites table p q) : p.point.1≤q.point.1 := by
  induction s with | done => rfl | step c s ih => exact c.order.1.le.trans ih

def HeldSites.ends {p q : End} : HeldSites table p q → Finset End
  | .done a => {a}
  | @step _ _ _ _ a _ _ _ t => insert a t.ends

theorem HeldSites.first_end {p q : End} (s : HeldSites table p q) : p∈s.ends := by cases s <;> simp [ends]

theorem HeldSites.boundaries {p q : End} (s : HeldSites table p q) : p=q ∨
    (∃ z, Nonempty (HeldCell table p z) ∧ z∈s.ends ∧ z.point.1≤q.point.1) ∧
    (∃ z, Nonempty (HeldCell table z q) ∧ z∈s.ends ∧ p.point.1≤z.point.1) := by
  induction s with
  | done => exact .inl rfl
  | @step p q r cell tail ih =>
    right
    refine ⟨⟨q,⟨cell⟩,Finset.mem_insert_of_mem tail.first_end,tail.order⟩,?_⟩
    rcases ih with same|⟨_,z,held,mem,le⟩
    · subst r; exact ⟨_,⟨cell⟩,Finset.mem_insert_self ..,le_rfl⟩
    · exact ⟨z,held,Finset.mem_insert_of_mem mem,cell.order.1.le.trans le⟩

theorem HeldSites.openings_named {a b : E} (s : HeldSites table (.equality a) (.equality b))
    (model : RoofSite T S D K a.point.1 b.point.1) (neg : ∀ x∈Ioo a.point.1 b.point.1, roof (UpperChain T) x<roof (UpperChain D) x)
    {z : Point} (vertex : z∈upperVertices T) (inside : z.1∈Ioo a.point.1 b.point.1) :
    (∃ p : C, .selected p∈s.ends ∧ p.origin.1≤b.point.1 ∧ Nonempty (Archived table (.equality a) (.selected p))) ∧
    (∃ q : C, .selected q∈s.ends ∧ a.point.1≤q.origin.1 ∧ Nonempty (Archived table (.selected q) (.equality b))) := by
  have noEq (e : E) (local_ : e.point.1∈Ioo a.point.1 b.point.1) : False :=
    (neg _ local_).ne (e.height.symm.trans (model.frontier_height e.facing (Ioo_subset_Icc_self local_)))
  rcases s.boundaries with same|⟨⟨p,⟨head⟩,pm,low⟩,q,⟨rear⟩,qm,high⟩
  · exact ((inside.1.trans inside.2).ne (congrArg (fun u : End => u.point.1) same)).elim
  constructor
  · cases head with
    | payload arc =>
      cases p with
      | selected c => exact ⟨c,pm,low,⟨arc⟩⟩
      | equality e =>
        have last : e.point.1=b.point.1 := low.antisymm (le_of_not_gt (fun h => noEq e ⟨arc.valid.2.1.1,h⟩))
        exact (equalities_empty a e arc.valid vertex ⟨inside.1.le,last ▸ inside.2.le⟩).elim
  · cases rear with
    | payload arc =>
      cases q with
      | selected c => exact ⟨c,qm,high,⟨arc⟩⟩
      | equality e =>
        have first : a.point.1=e.point.1 := high.antisymm (le_of_not_gt (fun h => noEq e ⟨h,arc.valid.2.1.1⟩))
        exact (equalities_empty e b arc.valid vertex ⟨first ▸ inside.1.le,inside.2.le⟩).elim

theorem HeldSites.openings {a b : E} (s : HeldSites table (.equality a) (.equality b))
    (model : RoofSite T S D K a.point.1 b.point.1) (neg : ∀ x∈Ioo a.point.1 b.point.1, roof (UpperChain T) x<roof (UpperChain D) x)
    {z : Point} (vertex : z∈upperVertices T) (inside : z.1∈Ioo a.point.1 b.point.1) :
    (∃ p : C, p.origin.1≤b.point.1 ∧ Nonempty (Archived table (.equality a) (.selected p))) ∧
    (∃ q : C, a.point.1≤q.origin.1 ∧ Nonempty (Archived table (.selected q) (.equality b))) := by
  obtain ⟨⟨p,_,lo,head⟩,q,_,hi,tail⟩ := s.openings_named model neg vertex inside
  exact ⟨⟨p,lo,head⟩,q,hi,tail⟩

/-- Reverse band records are in the same order as the forward tiling. -/
inductive Opposite (table : CandidateTable T) : List (SiteBand S T G) → Type
  | done : Opposite table []
  | forward (p q : SiteEnd S T G) {bs} (tail : Opposite table bs) : Opposite table (.ordinary (.normal p q)::bs)
  | reverse (e f : X) (a b : E) (lo : a.point=e.point) (hi : b.point=f.point) (cells : HeldSites table (.equality a) (.equality b))
      {bs} (tail : Opposite table bs) : Opposite table (.reversed (.equality e) (.equality f)::bs)

def Opposite.ends {bs : List (SiteBand S T G)} : Opposite (K:=K) table bs → Finset End
  | .done => ∅
  | .forward _ _ tail => tail.ends
  | .reverse _ _ a b _ _ cells tail => insert (.equality a) (insert (.equality b) (cells.ends∪tail.ends))

theorem Opposite.lookup_named {bs : List (SiteBand S T G)} (s : Opposite (K:=K) table bs) (e f : X)
    (hit : .reversed (.equality e) (.equality f)∈bs) :
    ∃ (a b : E) (cells : HeldSites table (.equality a) (.equality b)),
      a.point=e.point ∧ b.point=f.point ∧ .equality a∈s.ends ∧ .equality b∈s.ends ∧ cells.ends⊆s.ends := by
  induction s with
  | done => cases hit
  | forward p q tail ih => exact ih ((List.mem_cons.mp hit).resolve_left (by simp))
  | reverse i j a b lo hi cells tail ih =>
    rcases List.mem_cons.mp hit with eq|next
    · cases eq; exact ⟨a,b,cells,lo,hi,by simp [ends],by simp [ends],by intro z m; simp [ends,m]⟩
    · obtain ⟨u,v,held,h,k,un,vn,sub⟩ := ih next
      exact ⟨u,v,held,h,k,by simp [ends,un],by simp [ends,vn],by intro z m; simp [ends,sub m]⟩

theorem Opposite.lookup {bs : List (SiteBand S T G)} (s : Opposite (K:=K) table bs) (e f : X)
    (hit : .reversed (.equality e) (.equality f)∈bs) :
    ∃ a b : E, a.point=e.point ∧ b.point=f.point ∧ Nonempty (HeldSites table (.equality a) (.equality b)) := by
  induction s with
  | done => cases hit
  | forward p q tail ih => exact ih ((List.mem_cons.mp hit).resolve_left (by simp))
  | reverse i j a b lo hi cells tail ih =>
    rcases List.mem_cons.mp hit with eq|next
    · cases eq; exact ⟨a,b,lo,hi,⟨cells⟩⟩
    · exact ih next

theorem StoredSecond.opposite {A : Finset Point} {W : EdgeWindows T A} {arr last : ColumnArray (UpperChain T)}
    {bs : List (SiteBand S T G)} {out : List (List (CertifiedPiece S T G K))} {look : ℕ} (pass : StoredSecond W table arr bs last out look) :
    Nonempty (Opposite (K:=K) table bs) := by
  induction pass with
  | done => exact ⟨.done⟩
  | step first _ ih =>
    obtain ⟨tail⟩ := ih
    cases first with
    | forward => exact ⟨.forward _ _ tail⟩
    | backward arr e f a b lo hi width lp rp sites run saved =>
      have frame := CandidateFrame.start table _ e.point f.point width.le lp rp
      have start := run.archives table (by simpa only [SiteEnd.point,PayloadState.fresh,lo,hi] using frame)
      obtain ⟨cells,_⟩ := saved.held (fun u v h mem => (start _ _ _ mem).2)
      exact ⟨.reverse e f a b lo hi cells tail⟩

end DCH.Merger
