module

public import DCH.Merger.RestoreCells
import Mathlib.Tactic

/-! Recover the physical site records in both polarities. Adjacent
records of one polarity join on the identical equality or selected
owner, as certified by their common column on the original chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Piece" => CertifiedPiece S T H K

theorem SiteBand.fuse_normal {F : List (SiteBand S T H)} (p q : End) :
    SiteBand.ordinary (.normal p q) ∈ fuse F ↔ SiteBand.ordinary (.normal p q) ∈ F := by
  have put_keeps (b : SiteBand S T H) (G : List (SiteBand S T H)) :
      SiteBand.ordinary (.normal p q) ∈ put b G ↔ SiteBand.ordinary (.normal p q) ∈ b::G := by
    unfold put
    split <;> simp
  have norm (b : SiteBand S T H) : SiteBand.ordinary (.normal p q) = b.normalize ↔ SiteBand.ordinary (.normal p q)=b := by
    cases b with
    | ordinary b => cases b <;> simp [normalize]
    | reversed => simp [normalize]
  induction F with
  | nil => rfl
  | cons x xs ih =>
    change _ ∈ put x.normalize (fuse xs) ↔ _
    rw [put_keeps]
    simpa only [List.mem_cons] using or_congr (norm x) ih

/-- Retain precisely the payload state and absolute source indices of an
output slab, with its genuine forward or reversed orientation. -/
def CertifiedPiece.Archived (s : CandidateTable S) (t : CandidateTable T) : Piece → Type
  | .forward p q _ => Merger.Archived s p q
  | .backward p q _ => Merger.Archived t p q

theorem StoredSecondStep.archived {W : EdgeWindows T V} {s : CandidateTable S} {t : CandidateTable T}
    {arr b next result work} (step : StoredSecondStep (H:=H) (K:=K) W t arr b next result work)
    (front : ∀ p q, b=.ordinary (.normal p q) → Nonempty (Merger.Archived s p q)) :
    ∀ u∈result, Nonempty (u.Archived s t) := by
  cases step with
  | forward arr p q w =>
    intro z mem
    obtain rfl := List.mem_singleton.mp mem
    exact front p q rfl
  | backward arr e f a b ha hb wd lo hi sites run saved members =>
    have fr := CandidateFrame.start t arr e.point f.point wd.le lo hi
    have fr' : CandidateFrame t (SiteEnd.equality a).point (SiteEnd.equality b).point (t.interval arr e.point f.point).handle := by simpa only [SiteEnd.point,ha,hb] using fr
    intro z mem
    obtain ⟨p,q,w,rfl,h⟩ := members _ mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    cases y with
    | inverted => cases eq
    | normal p' q' st =>
      obtain ⟨rfl,rfl⟩ := Band.normal.inj eq
      obtain ⟨valid,backing⟩ := run.archives t fr' _ _ st hy
      exact ⟨⟨st,valid,backing⟩⟩

theorem StoredSecond.archived {W : EdgeWindows T V} {s : CandidateTable S} {t : CandidateTable T}
    {arr F last result work} (pass : StoredSecond (H:=H) (K:=K) W t arr F last result work)
    (ready : Available s F) : ∀ u∈result.flatten, Nonempty (u.Archived s t) := by
  induction pass with
  | done => intro _ h; cases h
  | step first rest ih =>
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact first.archived (fun p q eq => ready p q (List.mem_cons.mpr (.inl eq.symm))) v h
    · exact ih (fun p q mem => ready p q (List.mem_cons_of_mem _ mem)) v h

inductive ForwardSection (table : CandidateTable S) : {p q : End} → StoredSites p q → List Piece → Prop
  | empty (p : End) : ForwardSection table (.done p) []
  | cell {p q r : End} (a : Merger.Archived table p q) (w : SlabWitness S T H p.toRight q.toLeft)
      {ss : StoredSites q r} (rest : ForwardSection table ss tail) : ForwardSection table (.step a.cell ss) (.forward p q w :: tail)

theorem forward_section {F : List Piece} {r : ℝ} (s : CandidateTable S) (t : CandidateTable T) (p : End)
    (tile : CertifiedPiece.Tiles p.point.1 r F) (ready : ∀ u∈F, Nonempty (u.Archived s t))
    (forward : ∀ u∈F, ∃ a b w, u=.forward a b w) :
    ∃ (q : End) (ss : StoredSites p q), ForwardSection s ss F ∧ ss.Framed s ∧ q.point.1=r := by
  induction F generalizing p with
  | nil => exact ⟨p,_,.empty p,trivial,tile⟩
  | cons f F ih =>
    obtain ⟨a,b,w,rfl⟩ := forward f List.mem_cons_self
    obtain rfl := SiteEnd.column_injective (show p.point.1=a.point.1 from tile.1)
    obtain ⟨cell⟩ := ready _ List.mem_cons_self
    obtain ⟨q,ss,done,frame,eq⟩ := ih b tile.2.2 (fun x h => ready x (.tail _ h)) (fun x h => forward x (.tail _ h))
    exact ⟨_,_,.cell cell w done,⟨cell.cell_framed,frame⟩,eq⟩

end DCH.Merger
