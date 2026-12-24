module

public import DCH.Merger.PayloadSites
import Mathlib.Tactic

/-! Consecutive positive forward bands produced by geometric refinement
are themselves a valid stable sequence for the next replacement. Stored
brackets are passed unchanged between consecutive calls. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H

theorem SiteEnd.column_injective : Function.Injective (fun p : End => p.point.1) := by
  intro p q eq
  cases p with
  | equality a =>
    cases q with
    | selected c => exact ((a.no_vertex c.rays.vertex) eq.symm).elim
    | equality b =>
      have endpoints : (a.l,a.r)=(b.l,b.r) := by
        by_contra ne
        rcases edges_ordered upperVertex_x_injective a.edge b.edge ne with l|r
        · exact (a.column.2.trans_le (l.trans b.column.1.le)).ne eq
        · exact (b.column.2.trans_le (r.trans a.column.1.le)).ne eq.symm
      have point : a.point=b.point := Prod.ext eq (a.height.trans ((congrArg (Overlay.roof (UpperChain S)) eq).trans b.height.symm))
      obtain ⟨a₁,a₂⟩ := Prod.mk.inj endpoints
      cases a; cases b; congr
  | selected a =>
    cases q with
    | equality b => exact ((b.no_vertex a.rays.vertex) eq).elim
    | selected b =>
      have same := upperVertex_x_injective a.rays.vertex b.rays.vertex eq
      cases a with
      | mk p r inside lt rt lp rp le re =>
        cases b with
        | mk q s inside' lt' rt' lp' rp' le' re' =>
          dsimp only at same
          subst q
          have ⟨right,left⟩ := r.directions_congr s rfl
          have rays : r=s := by cases r; cases s; congr
          subst s
          obtain ⟨_,_,_,_,_,lo,_,hi⟩ := r.exits inside
          obtain rfl := ((lo _ lp.le).mp le).trans ((lo _ lp'.le).mp le').symm
          obtain rfl := ((hi _ rp.le).mp re).trans ((hi _ rp'.le).mp re').symm
          rfl

def StoredSites.append {a b c : End} (l : StoredSites a b) (r : StoredSites b c) : StoredSites a c :=
  match l with | .done _ => r | .step cell tail => .step cell (tail.append r)

def StoredCell.fromNormal {p q : End} {s : PayloadState S} (ok : (StoredBand.normal p q s).Valid) : StoredCell p q := by
  obtain ⟨rows,ord,colors,_⟩ := ok
  cases p with
  | equality e => exact .opened _ _ s.rows rows (.inl rfl) ord.1.le
  | selected a =>
    cases q with
    | equality e => exact .opened _ _ s.rows rows (.inr rfl) ord.1.le
    | selected b => exact .suspended a b s rows ord.2 colors

/-- This inductive correspondence identifies the physical origin of each
old handle in the later site sequence. -/
inductive Saved : {p q : End} → List (StoredBand S T H) → StoredSites p q → Prop
  | done (p : End) : Saved [] (.done p)
  | step {p q r : End} {bs : List (StoredBand S T H)} {tail : StoredSites q r} (s : PayloadState S) (ok : (StoredBand.normal p q s).Valid)
      (rest : Saved (p:=q) (q:=r) bs tail) : Saved (.normal p q s :: bs) (.step (.fromNormal ok) tail)

theorem Saved.append {p q r : End} {F G : List (StoredBand S T H)} {l : StoredSites p q} {t : StoredSites q r}
    (lo : Saved F l) (hi : Saved G t) : Saved (F++G) (l.append t) := by
  induction lo with
  | done => exact hi
  | step s ok _ ih => exact .step s ok (ih hi)

theorem PayloadRun.saved {W : EdgeWindows S U} {p q : End} {s bs n} (run : PayloadRun W p q s bs n)
    (normal : ∀ e f, StoredBand.inverted e f ∉ bs) : ∃ sites : StoredSites p q, Saved bs sites := by
  induction run with
  | zero eq =>
    obtain rfl := SiteEnd.column_injective eq
    exact ⟨_,.done _⟩
  | suspend f a ord rows =>
    have ok : (StoredBand.normal _ _ a.saved).Valid := ⟨rows,ord,f.bits,a.covered⟩
    exact ⟨_,.step a.saved ok (.done _)⟩
  | select f a c eq l r _ _ ih₁ ih₂ =>
    obtain ⟨F,hF⟩ := ih₁ (fun e g hm => normal e g (List.mem_append_left _ hm))
    obtain ⟨G,hG⟩ := ih₂ (fun e g hm => normal e g (List.mem_append_right _ hm))
    exact ⟨_,hF.append hG⟩
  | invert f a e g => exact (normal e g (List.mem_append_right _ List.mem_cons_self)).elim

end DCH.Merger
