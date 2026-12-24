module

public import DCH.Merger.ReestablishGapState
public import DCH.Merger.ExtendedCell
import Mathlib.Tactic

/-! One persistent reverse archive admits both ordinary saved array
queries and a suspended three-block join. Appending independently
repaired subarchives preserves the exact splitter potential. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray TreeSplitter Overlay
variable {S T : Finset Point} {K : Finset Shortcut} {table : CandidateTable T}
local notation "End" => SiteEnd T S K
local notation "C" => PointCertificate T S K

inductive HeldCell (table : CandidateTable T) : End → End → Type
  | payload {p q : End} (archive : Archived table p q) : HeldCell table p q
  | joined (p q : C) (read : ℝ→SiteInput T) (state : GapState read p q) (sep : p.right.1<q.left.1)
      (full : Slice (SiteInput T)) (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame table p.origin q.origin full)
      (keys : state.keys=full.items.map (fun u => u.p.1)) : HeldCell table (.selected p) (.selected q)

def HeldCell.energy {p q : End} : HeldCell table p q → ℕ
  | .payload archive => archive.cell.energy
  | .joined _ _ _ state _ full .. => joinedAnswerCredit (.pause state.splitter)+4*full.size+4

theorem HeldCell.order {p q : End} (c : HeldCell table p q) : p.Ordered q := by
  cases c with
  | payload a => exact a.valid.2.1
  | joined p q _ _ sep => exact ⟨p.origin_mem.2.trans_lt (sep.trans_le q.origin_mem.1),sep⟩

inductive HeldSites (table : CandidateTable T) : End → End → Type
  | done (p : End) : HeldSites table p p
  | step {p q r : End} (cell : HeldCell table p q) (more : HeldSites table q r) : HeldSites table p r

def HeldSites.energy {p q : End} : HeldSites table p q → ℕ
  | .done _ => 0
  | .step c t => c.energy+t.energy

def HeldSites.append {p q r : End} : HeldSites table p q → HeldSites table q r → HeldSites table p r
  | .done _,t => t
  | .step c s,t => .step c (s.append t)

theorem HeldSites.append_energy {p q r : End} (s : HeldSites table p q) (t : HeldSites table q r) :
    (s.append t).energy=s.energy+t.energy := by
  induction s with
  | done => simp [append,energy]
  | step _ _ ih => simp only [append,energy,ih,Nat.add_assoc]

def HeldSites.origins {p q : End} : HeldSites table p q → Finset Point
  | .done _ => ∅
  | @step _ _ _ _ a b _ _ t => ((a.names++b.names).map PointCertificate.origin).toFinset ∪ t.origins

theorem HeldSites.append_origins {p q r : End} (s : HeldSites table p q) (t : HeldSites table q r) :
    (s.append t).origins=s.origins∪t.origins := by
  induction s with
  | done => simp [append,origins]
  | step c tail ih => simp [append,origins,ih,Finset.union_assoc]

theorem Saved.held_origins {p q : End} {sites : StoredSites p q} {bands : List (StoredBand T S K)} (saved : Saved bands sites)
    (frame : ∀ a b s, StoredBand.normal a b s∈bands → CandidateFrame table a.point b.point s.rows) :
    ∃ ready : HeldSites table p q, ready.energy=(bands.map StoredBand.openCredit).sum ∧ ready.origins=storedOrigins bands := by
  induction saved with
  | done p => exact ⟨.done p,rfl,by simp [HeldSites.origins,storedOrigins]⟩
  | @step p q r bands tail state valid prev ih =>
    obtain ⟨rest,bank,orig⟩ := ih (fun a b s m => frame a b s (List.mem_cons_of_mem _ m))
    let record : Archived table p q := ⟨state,valid,frame p q state List.mem_cons_self⟩
    exact ⟨.step (.payload record) rest,congrArg₂ Nat.add record.cell_energy bank,by simp [HeldSites.origins,orig,storedOrigins,StoredBand.names,Finset.union_assoc]⟩

theorem Saved.held {p q : End} {sites : StoredSites p q} {bands : List (StoredBand T S K)} (saved : Saved bands sites)
    (frame : ∀ a b s, StoredBand.normal a b s∈bands → CandidateFrame table a.point b.point s.rows) :
    ∃ ready : HeldSites table p q, ready.energy=(bands.map StoredBand.openCredit).sum := by
  obtain ⟨ready,cost,_⟩ := saved.held_origins frame
  exact ⟨ready,cost⟩

theorem Extended.held {p q : End} {arr : ColumnArray (UpperChain T)} {old fresh : ℕ} (out : Extended table arr p q old fresh) :
    ∃ ready : HeldSites table p q, ready.energy=(out.bands.map StoredBand.credit).sum := by
  obtain ⟨ready,bank⟩ := out.saved.held out.frames
  exact ⟨ready,bank.trans (congrArg List.sum (out.run.open_credits (fun _ => rfl)))⟩

end DCH.Merger
