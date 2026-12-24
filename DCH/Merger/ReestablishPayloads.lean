module

public import DCH.Merger.ReestablishHeldCore
import Mathlib.Tactic

/-! Retain the exact state of each paused numeric splitter in the reverse archive. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

inductive KeptPayloads (tab : CandidateTable T) :
    {p q : End} → List Inv → HeldSites tab p q → Prop
  | nil (p : End) : KeptPayloads tab [] (.done p)
  | cons {p q r : End} (rec_ : Archived tab p q) {tail : HeldSites tab q r}
      (more : KeptPayloads tab bands tail) :
    KeptPayloads tab (.normal p q rec_.saved::bands) (.step (.payload rec_) tail)

theorem Saved.keep_payloads {p q : End} {sites : StoredSites p q} {bands : List Inv} (saved : Saved bands sites)
    (frame : ∀ a b s, StoredBand.normal a b s∈bands → CandidateFrame tab a.point b.point s.rows) :
    ∃ ready : HeldSites tab p q, KeptPayloads tab bands ready ∧
      ready.energy=(bands.map StoredBand.openCredit).sum := by
  induction saved with
  | done p => exact ⟨.done p,.nil _,rfl⟩
  | @step p q r bands tail state valid prev ih =>
    obtain ⟨rest,real,bank⟩ := ih (fun a b s m => frame a b s (List.mem_cons_of_mem _ m))
    let record : Archived tab p q := ⟨state,valid,frame p q state List.mem_cons_self⟩
    exact ⟨.step (.payload record) rest,.cons record real,congrArg₂ Nat.add record.cell_energy bank⟩


theorem KeptPayloads.origins {p q : End} {bands : List Inv} {ready : HeldSites tab p q}
    (h : KeptPayloads tab bands ready) : ready.origins=storedOrigins bands := by
  induction h with
  | nil => simp [HeldSites.origins,storedOrigins]
  | cons rec_ _ ih => simp [HeldSites.origins,ih,storedOrigins,StoredBand.names,Finset.union_assoc]

end DCH.Merger
