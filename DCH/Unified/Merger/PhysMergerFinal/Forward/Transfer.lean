module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Adjust
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

open TieBookWrapper (Row)
variable {ds : List Span} {ids : List ℕ} {frame : Heap} {inv : Bool}


theorem adjust_runs (nil : u.reg (primary (slot (arg 9))) = .nil)
    (managed : Managed base g xs z (d::ds)) (rows : Region u.heap g ids) (move : Move) :
    ∃ v z' h, (adjust.toRoutine jump).Runs (u.extend (record z xs move)) (v.extend z') 15 (u.size+1) ∧
      Change g h u v ids ∧ Managed base h xs z' (move.children d ++ ds) ∧ z' 0 = z 0 := by
  obtain ⟨ks,region,top,cells,lead⟩ := managed
  change Cells xs g ds ks at cells
  change Leads z xs d at lead
  cases move with
  | pause =>
    cases ds with
    | nil =>
      cases ks with
      | cons => exact False.elim cells
      | nil =>
        exact ⟨u,_,g,(Step.sound _ _ (adjust_empty nil top)).1,
          ⟨rfl,rows,fun _ _ => rfl,Nat.le_add_right ..⟩,
          ⟨[],region,by simpa +decide [record] using top,True.intro,True.intro⟩,
          by simp +decide [record]⟩
    | cons next ds =>
      cases ks with
      | nil => exact False.elim cells
      | cons i ks =>
        obtain ⟨read,tail⟩ := cells
        have live := Finmap.mem_of_lookup_eq_some read
        have keep (j) (m : j ∈ ks) : (g.erase i).lookup j = g.lookup j := by
          apply Finmap.lookup_erase_ne
          exact fun e => (List.nodup_cons.mp region.unique).1 (e ▸ m)
        refine ⟨_,_,_,(Step.sound _ _ (adjust_pop nil top (rows.keep _ _ read))).1,
          Change.erase rows live,⟨ks,region.erase,?_,Cells.move tail keep,?_⟩,?_⟩
        · simp [popRegs]
        · change Leads _ _ next
          simp +decide [Leads,popRegs]
        simp +decide [popRegs,record]
  | split inv m =>
    let n := u.heap.keys.sup Nat.succ
    let r := savedRow xs (stored d m inv) ks
    have off : n ∉ u.heap := FingerTree24Mut.fresh_notMem_heap _
    have free : n ∉ g := fun m => off ((rows.domain _).mpr (.inr m))
    have tail : Cells xs (g.insert n r) ds ks := by
      apply cells.move
      intro i mi
      apply Finmap.lookup_insert_of_ne
      exact fun e => free (e ▸ (region.domain _).mpr (.inl mi))
    refine ⟨_,_,_,(Step.sound _ _ (adjust_push nil top lead inv m)).1,
      Change.insert rows off r,⟨n::ks,region.insert free r,?_,?_,?_⟩,?_⟩
    · cases inv <;> simp +decide [pushRegs,pointer,n]
    · cases inv <;> exact ⟨Finmap.lookup_insert _,tail⟩
    · cases inv <;> simp +decide [Active,Move.children,Leads,pushRegs,record,
        lead.1,lead.2,Span.left,Span.right]
    cases inv <;> simp +decide [pushRegs,record]

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
