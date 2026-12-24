module

public import DCH.Merger.MixedPhaseOne
public import DCH.Merger.SpliceSecondPaid
import Mathlib.Tactic

/-! Phase II on a slab whose outermost temporary boundaries may fall
inside reverse streaks. The complete bands undergo the same actual second
phase as in a forward-guarded slab. Only the two exterior pieces can require
the paper's extension or join with a retained splitter. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "B" => SiteBand S T H
local notation "A" => ColumnArray (UpperChain T)
local notation "Pieces" => List (CertifiedPiece S T H K)

def SiteBand.fringe (b : B) := b.leftCut || b.rightCut

private theorem count_endpoint {l r : ℝ} {F : List B} (tile : SiteBand.Tiling U l r F) (d : Bool)
    (mark : B → Bool) (hit : ∀ b ∈ F, mark b = true → (if d then b.hi else b.lo) = (if d then r else l)) :
    F.countP mark ≤ 1 := by
  induction tile with
  | nil => simp
  | @cons b r tail sound width rest ih =>
    cases d with
    | false =>
      have none (c : B) (mem : c ∈ tail) : mark c = false := by
        cases h : mark c with
        | false => rfl
        | true =>
          have ll := (rest.restrictions c mem).2.1
          have eq := hit c (List.mem_cons_of_mem _ mem) h
          simp only [Bool.false_eq_true,↓reduceIte] at eq
          exact (width.not_ge (ll.trans_eq eq)).elim
      have zero_ : tail.countP mark=0 := List.countP_eq_zero.mpr (fun c h => by simp [none c h])
      cases h : mark b <;> simp [zero_,h]
    | true =>
      by_cases h : mark b = true
      · have br : b.hi = r := by simpa using hit b List.mem_cons_self h
        have empty : tail=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro c mem
          obtain ⟨_,ll,ww,rr⟩ := rest.restrictions c mem
          exact ww.not_ge (rr.trans (br ▸ ll))
        simp [empty,h]
      · have tailCount := ih (fun c mem => hit c (List.mem_cons_of_mem _ mem))
        simpa [List.countP_cons,h] using tailCount

theorem SiteBand.Fused.fringe_length {l r : ℝ} {F : List B} (sound : SiteBand.Fused U l r F) :
    (F.filter SiteBand.fringe).length ≤ 2 := by
  have left_ := count_endpoint sound.tiling false SiteBand.leftCut (fun b mem h => (sound.ends b mem).1 h)
  have right_ := count_endpoint sound.tiling true SiteBand.rightCut (fun b mem h => (sound.ends b mem).2 h)
  have sum (L : List B) : L.countP SiteBand.fringe ≤ L.countP SiteBand.leftCut+L.countP SiteBand.rightCut := by
    induction L with
    | nil => simp
    | cons b L ih =>
      cases h : b.leftCut <;> cases g : b.rightCut <;> simp [SiteBand.fringe,h,g] <;> omega
  rw [←List.countP_eq_length_filter]
  have := sum F
  omega

theorem complete_at_reverse {l r : ℝ} {F : List B} (clean : SiteBand.Fused U l r F)
    (forward : RoofSite S T U H l r) (reverse : RoofSite T S V K l r)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ h ∈ K, h.Local (upperClosure T) (upperClosure S))
    (span : ∀ x ∈ Icc l r, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (W : EdgeWindows T V) (t : CandidateTable T) (arr : A) (valid : ∀ e f, SiteBand.reversed (.equality e) (.equality f) ∈ F →
      arr.Valid e.point.1 ∧ arr.Valid f.point.1) :
    let core := F.filter (fun b => !b.fringe)
    ∃ (result : List Pieces) (last : A) (work : ℕ), StoredSecond W t arr core last result work ∧
      core.Forall₂ (fun b pieces => CertifiedPiece.Tiles b.lo b.hi pieces) result := by
  have each (b : B) (member : b∈F) (closed : b.fringe=false) (arr : A) (validEnds : ∀ e f, b=.reversed (.equality e) (.equality f) → arr.Valid e.point.1 ∧ arr.Valid f.point.1) :
      ∃ (result : Pieces) (next : A) (work : ℕ), StoredSecondStep W t arr b next result work ∧
        CertifiedPiece.Tiles b.lo b.hi result ∧ ∀ x, b.hi≤x → arr.Valid x → next.Valid x := by
    obtain ⟨sound,ll,ord,rr⟩ := clean.tiling.restrictions b member
    cases b with
    | ordinary b =>
      cases b with
      | normal p q => exact ⟨_,_,_,.forward arr p q sound.1.some,⟨rfl,ord,rfl⟩,fun _ _ h => h⟩
      | inverted e f => exact (clean.ordinary _ member e f rfl).elim
    | reversed a b =>
      cases a with
      | cut x => simp [SiteBand.fringe,SiteBand.leftCut] at closed
      | equality e =>
        cases b with
        | cut x => simp [SiteBand.fringe,SiteBand.rightCut] at closed
        | equality f =>
          obtain ⟨v₁,v₂⟩ := validEnds e f rfl
          obtain ⟨a,b,bs,n,sites,ha,hb,run,saved,tiles,all⟩ := reverse_payload e f ord
            (forward.restrict ll rr) (reverse.restrict ll rr) cuts revCuts
            (fun x h => span x ⟨ll.trans h.1,h.2.trans rr⟩) sound.2.2 W t arr v₁ v₂
          obtain ⟨result,cover,mem⟩ := CertifiedPiece.fromReversed (H:=H) tiles all
          exact ⟨_,_,_,.backward arr e f a b ha hb ord v₁ v₂ sites run saved mem,cover,
            fun _ after h => t.interval_rest arr e.point f.point ord.le v₁ v₂ h after⟩
  have tiling := clean.tiling
  clear clean forward reverse cuts revCuts span
  induction tiling generalizing arr with
  | nil => exact ⟨[],_,0,.done arr,.nil⟩
  | cons b sound width rest ih =>
    have more := fun c (m : c ∈ _) => each c (List.mem_cons_of_mem b m)
    cases h : b.fringe with
    | false =>
      obtain ⟨head,next,m,worked,cover,post⟩ := each b List.mem_cons_self h arr (fun e f eq => valid e f (eq ▸ List.mem_cons_self))
      obtain ⟨back,last,n,more,covered⟩ := ih next (fun e f mem => by
        obtain ⟨lo,hi⟩ := valid e f (List.mem_cons_of_mem _ mem)
        obtain ⟨_,le,lt,_⟩ := rest.restrictions _ mem
        exact ⟨post _ le lo,post _ (le.trans lt.le) hi⟩) more
      simp only [List.filter_cons,h,Bool.not_false,↓reduceIte]
      exact ⟨_,_,_,.step worked more,.cons cover covered⟩
    | true =>
      simpa only [List.filter_cons,h,Bool.not_true,Bool.false_eq_true,↓reduceIte] using
        ih arr (fun e f mem => valid e f (List.mem_cons_of_mem _ mem)) more

theorem complete_inside_bands {l r : ℝ} {F : List B} (clean : SiteBand.Fused U l r F)
    (forward : RoofSite S T U H l r) (reverse : RoofSite T S V K l r)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ h ∈ K, h.Local (upperClosure T) (upperClosure S))
    (span : ∀ x ∈ Icc l r, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (W : EdgeWindows T V) (t : CandidateTable T) (arr : A) (valid : ∀ x ∈ Icc l r, arr.Valid x) :
    let core := F.filter (fun b => !b.fringe)
    ∃ (result : List Pieces) (last : A) (work : ℕ), StoredSecond W t arr core last result work ∧
      core.Forall₂ (fun b pieces => CertifiedPiece.Tiles b.lo b.hi pieces) result := by
  apply complete_at_reverse clean forward reverse cuts revCuts span W t arr
  intro e f mem
  obtain ⟨_,lo,lt,hi⟩ := clean.tiling.restrictions _ mem
  exact ⟨valid _ ⟨lo,lt.le.trans hi⟩,valid _ ⟨lo.trans lt.le,hi⟩⟩

end DCH.Merger
