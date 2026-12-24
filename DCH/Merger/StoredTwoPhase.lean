module

public import DCH.Merger.PayloadReverse
public import DCH.Merger.TwoPhase
import Mathlib.Tactic

/-! One shared array holds the candidates for every reverse-phase site.
The two monotone cuts advance its live range as streaks are processed.
Every returned reversed streak retains a chain of reusable suspended sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "A" => ColumnArray (UpperChain T)
local notation "Pieces" => List (CertifiedPiece S T H K)

inductive StoredSecondStep (W : EdgeWindows T V) (t : CandidateTable T) : A → SiteBand S T H → A → Pieces → ℕ → Prop
  | forward (arr : A) (p q : SiteEnd S T H) (w : SlabWitness S T H p.toRight q.toLeft) :
      StoredSecondStep W t arr (.ordinary (.normal p q)) arr [.forward p q w] 0
  | backward (arr : A) (e f : EdgeEquality S T H) (a b : EdgeEquality T S K) (left : a.point=e.point) (right : b.point=f.point)
      (width : e.point.1 < f.point.1) (lo : arr.Valid e.point.1) (hi : arr.Valid f.point.1)
      (sites : StoredSites (.equality a) (.equality b))
      (run : PayloadRun W (.equality a) (.equality b) (.fresh (t.interval arr e.point f.point).handle) bs n)
      (saved : Saved bs sites)
      (all : ∀ z ∈ result, ∃ u v c, z = .backward u v c ∧ Band.normal u v ∈ bs.map StoredBand.band) :
      StoredSecondStep W t arr (.reversed (.equality e) (.equality f)) (t.interval arr e.point f.point).rest result
        (t.interval arr e.point f.point).work

inductive StoredSecond (W : EdgeWindows T V) (t : CandidateTable T) : A → List (SiteBand S T H) → A → List Pieces → ℕ → Prop
  | done (arr : A) : StoredSecond W t arr [] arr [] 0
  | step (first : StoredSecondStep W t arr b next head m) (more : StoredSecond W t next tail last back n) :
      StoredSecond W t arr (b::tail) last (head::back) (m+n)

theorem StoredSecondStep.lookup_cost {W : EdgeWindows T V} {t : CandidateTable T} {arr b next result work}
    (trace : StoredSecondStep (S:=S) (H:=H) (K:=K) W t arr b next result work) :
    work+SplitArray.potential next.keys.size ≤ SplitArray.potential arr.keys.size+23 := by
  cases trace with
  | forward => omega
  | backward => exact t.interval_cost _ _ _

theorem StoredSecond.lookup_cost {W : EdgeWindows T V} {t : CandidateTable T} {arr F last result work}
    (trace : StoredSecond (S:=S) (H:=H) (K:=K) W t arr F last result work) :
    work+SplitArray.potential last.keys.size ≤ SplitArray.potential arr.keys.size+23*F.length := by
  induction trace with
  | done => simp
  | step first _ ih => have h := first.lookup_cost; simp; omega

theorem complete_stored_phases {l r : ℝ} {input : List (SiteBand S T H)}
    (tile : SiteBand.Tiling U l r input) (forward : RoofSite S T U H l r) (reverse : RoofSite T S V K l r)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ h ∈ K, h.Local (upperClosure T) (upperClosure S))
    (span : ∀ x ∈ Icc l r, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (guards : roof (UpperChain S) l ≤ roof (UpperChain U) l ∧ roof (UpperChain S) r ≤ roof (UpperChain U) r)
    (W : EdgeWindows T V) (t : CandidateTable T) (arr : A) (valid : ∀ x ∈ Icc l r, arr.Valid x) :
    ∃ (results : List Pieces) (last : A) (work : ℕ), StoredSecond W t arr (SiteBand.fuse input) last results work ∧
      CertifiedPiece.Tiles l r results.flatten := by
  obtain ⟨clean,ends,norm⟩ := SiteBand.fuse_correct tile forward
  have each (b : SiteBand S T H) (member : b ∈ SiteBand.fuse input) (arr : A) (v₁ : arr.Valid b.lo) (v₂ : arr.Valid b.hi) :
      ∃ (result : Pieces) (next : A) (work : ℕ), StoredSecondStep W t arr b next result work ∧
        CertifiedPiece.Tiles b.lo b.hi result ∧ ∀ x, b.hi≤x → arr.Valid x → next.Valid x := by
    obtain ⟨sound,ll,ord,rr⟩ := clean.restrictions b member
    cases b with
    | ordinary b =>
      cases b with
      | normal p q =>
        let w := sound.1.some
        exact ⟨_,_,_,.forward arr p q w,⟨rfl,ord,rfl⟩,fun _ _ h => h⟩
      | inverted e f => exact (norm _ member e f rfl).elim
    | reversed a b =>
      cases a with
      | cut x =>
        have eq : x=l := (ends _ member).1 rfl
        exact (sound.1.not_ge (eq ▸ guards.1)).elim
      | equality e =>
        cases b with
        | cut x =>
          have eq : x=r := (ends _ member).2 rfl
          exact (sound.2.1.not_ge (eq ▸ guards.2)).elim
        | equality f =>
          obtain ⟨a,b,bs,n,sites,ha,hb,run,saved,tiles,all⟩ := reverse_payload e f ord
            (forward.restrict ll rr) (reverse.restrict ll rr) cuts revCuts
            (fun x h => span x ⟨ll.trans h.1,h.2.trans rr⟩) sound.2.2 W t arr v₁ v₂
          obtain ⟨result,cover,mem⟩ := CertifiedPiece.fromReversed (H:=H) tiles all
          exact ⟨_,_,_,.backward arr e f a b ha hb ord v₁ v₂ sites run saved mem,cover,
            fun _ after h => t.interval_rest arr e.point f.point ord.le v₁ v₂ h after⟩
  generalize eq : SiteBand.fuse input = seq at clean each ⊢
  clear ends norm eq tile forward reverse guards span
  induction clean generalizing arr with
  | nil => exact ⟨[],_,0,.done arr,rfl⟩
  | cons b sound width rest ih =>
    obtain ⟨head,next,m,worked,cover,post⟩ := each b (by simp) arr (valid _ ⟨le_rfl,width.le.trans rest.span⟩)
      (valid _ ⟨width.le,rest.span⟩)
    obtain ⟨back,last,n,more,covered⟩ := ih next (fun x h => post x h.1 (valid x ⟨width.le.trans h.1,h.2⟩))
      (fun z h => each z (List.mem_cons_of_mem _ h))
    exact ⟨_,_,_,.step worked more,cover.append covered⟩

end DCH.Merger
