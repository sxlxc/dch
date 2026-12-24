module

public import DCH.Merger.MergeReverseBands
import Mathlib.Tactic

/-! Two-way separation certificates on an ordinary portion of the
replacement whose outer guards have the original forward polarity. The
first phase can contain arbitrarily many initially inverted site boundaries.
Only actual contacts delimit the second phase's new reversed streaks. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter

variable {S T U V : Finset Point} {H K : Finset Shortcut}

inductive CertifiedPiece (S T : Finset Point) (H K : Finset Shortcut) where
  | forward (p q : SiteEnd S T H) (clear : SlabWitness S T H p.toRight q.toLeft)
  | backward (p q : SiteEnd T S K) (clear : SlabWitness T S K p.toRight q.toLeft)

namespace CertifiedPiece

def lo : CertifiedPiece S T H K → ℝ | .forward p .. | .backward p .. => p.point.1

def hi : CertifiedPiece S T H K → ℝ | .forward _ q _ | .backward _ q _ => q.point.1

def Tiles (l r : ℝ) : List (CertifiedPiece S T H K) → Prop
  | [] => l=r
  | b::rest => l=b.lo ∧ b.lo < b.hi ∧ Tiles b.hi r rest

theorem Tiles.append {l m r : ℝ} {F G : List (CertifiedPiece S T H K)} (left : Tiles l m F) (right : Tiles m r G) :
    Tiles l r (F++G) := by
  induction F generalizing l with
  | nil => exact (show l=m from left) ▸ right
  | cons _ _ ih => exact ⟨left.1,left.2.1,ih left.2.2⟩

theorem fromReversed {l r : ℝ} {bs : List (Band T S K)} (tiling : Band.Tiles l r bs)
    (sound : ∀ z ∈ bs, ∃ a b, z = .normal a b ∧ Nonempty (SlabWitness T S K a.toRight b.toLeft)) :
    ∃ pieces : List (CertifiedPiece S T H K), Tiles l r pieces ∧
      ∀ z ∈ pieces, ∃ a b c, z = .backward a b c ∧ Band.normal a b ∈ bs := by
  induction bs generalizing l with
  | nil => exact ⟨[],tiling,by simp⟩
  | cons z bs ih =>
    obtain ⟨a,b,rfl,⟨c⟩⟩ := sound z (by simp)
    obtain ⟨pieces,covers,contains⟩ := ih tiling.2.2 (fun z h => sound z (List.mem_cons_of_mem _ h))
    refine ⟨.backward a b c :: pieces,⟨tiling.1,tiling.2.1,covers⟩,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|rest
    · exact ⟨_,_,_,rfl,by simp⟩
    · obtain ⟨q,p,d,rfl,h⟩ := contains z rest
      exact ⟨_,_,_,rfl,List.mem_cons_of_mem _ h⟩

end CertifiedPiece

/-- The second-phase output for one fused band retains the call to the
splitter on the opposite chain, as well as the completed slab witnesses. -/
inductive PhaseTwo (W : EdgeWindows T V) : SiteBand S T H → List (CertifiedPiece S T H K) → Prop
  | forward (p q : SiteEnd S T H) (s : SlabWitness S T H p.toRight q.toLeft) :
      PhaseTwo W (.ordinary (.normal p q)) [.forward p q s]
  | backward (e f : EdgeEquality S T H) (a b : EdgeEquality T S K) (d : SiteInput T)
      (left : a.point=e.point) (right : b.point=f.point)
      (run : let s := ofList (siteKeys T a.point b.point) (siteKeys_sorted ..)
        PhaseRun (chainRecord T d) W (.equality a) (.equality b) s.items (close s) bs n)
      (all : ∀ z ∈ result, ∃ u v c, z = .backward u v c ∧ Band.normal u v ∈ bs) :
      PhaseTwo W (.reversed (.equality e) (.equality f)) result

theorem complete_two_phases {l r : ℝ} {input : List (SiteBand S T H)}
    (tile : SiteBand.Tiling U l r input) (forward : RoofSite S T U H l r) (reverse : RoofSite T S V K l r)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ h ∈ K, h.Local (upperClosure T) (upperClosure S))
    (span : ∀ x ∈ Icc l r, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (guards : roof (UpperChain S) l ≤ roof (UpperChain U) l ∧ roof (UpperChain S) r ≤ roof (UpperChain U) r)
    (W : EdgeWindows T V) :
    ∃ results : List (List (CertifiedPiece S T H K)), List.Forall₂ (PhaseTwo W) (SiteBand.fuse input) results ∧
      CertifiedPiece.Tiles l r results.flatten := by
  obtain ⟨clean,ends,norm⟩ := SiteBand.fuse_correct tile forward
  have each (b : SiteBand S T H) (member : b ∈ SiteBand.fuse input) : ∃ result : List (CertifiedPiece S T H K),
      PhaseTwo W b result ∧ CertifiedPiece.Tiles b.lo b.hi result := by
    obtain ⟨sound,ll,ord,rr⟩ := clean.restrictions b member
    cases b with
    | ordinary b =>
      cases b with
      | normal p q =>
        let s := sound.1.some
        exact ⟨[.forward p q s],.forward p q s,rfl,ord,rfl⟩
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
          obtain ⟨a,b,d,ea,fb,bs,n,run,tiles,all⟩ := reverse_streak e f ord
            (forward.restrict ll rr) (reverse.restrict ll rr) cuts revCuts
            (fun x h => span x ⟨ll.trans h.1,h.2.trans rr⟩) sound.2.2 W
          obtain ⟨result,covers,contains⟩ := CertifiedPiece.fromReversed (H := H) tiles all
          exact ⟨result,.backward e f a b d ea fb run contains,covers⟩
  generalize eq : SiteBand.fuse input = seq at clean each ⊢
  clear ends norm eq tile forward reverse guards span
  induction clean with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons b sound width rest ih =>
    obtain ⟨head,worked,tile⟩ := each b (by simp)
    obtain ⟨tail,done,span⟩ := ih (fun z h => each z (List.mem_cons_of_mem _ h))
    exact ⟨head::tail,.cons worked done,tile.append span⟩

end DCH.Merger
