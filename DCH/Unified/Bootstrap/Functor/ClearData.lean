module

public import DCH.Unified.Bootstrap.Functor.ClearBank
import Mathlib.Tactic

/-! Sweep the primary first, while the line descriptors are still valid
targets of ticket field 6. Navigation then leaves exactly the clean book. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

def clearData (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (RegisterMap.program (primaryClear12 J) (primMap J S))
    (.seq (guard J S) (RegisterMap.program (PolyNavAlloc.polyNavClear S) (navMap J S))
      (RegisterMap.program ticketClear12 (ticketMap J S)))

theorem clearData_runs (ok : Valid J cp u x amount) (s : Mem J S) {frame : Rows 12}
    (heap : s.heap = x.data ∪ frame) (dis : x.data.Disjoint frame)
    (args : ∀ k, s.reg (saved J S k) = x.bank k) :
    ∃ t work, (clearData J S).Runs s t work (s.size + 1) ∧ t.heap = frame ∧
      t.reg (header J S) = s.reg (header J S) ∧
      work ≤ (S.clearC + 30) * (x.owned.keys.card + 1) +
        sweepRate J * (1 + x.prim.keys.card) + (4 * x.tickets.keys.card + 20) + 2 := by
  obtain ⟨ofr, pf⟩ := rows_disjoint_union_left.mp dis
  obtain ⟨tf, rf⟩ := rows_disjoint_union_left.mp ofr
  obtain ⟨tp, rp⟩ := rows_disjoint_union_left.mp ok.apart
  have start : s.heap = x.tickets ∪ (x.prim ∪ (x.rest ∪ frame)) := by
    rw [heap, Image.data, Image.owned, rows_union_assoc x.tickets, rows_union_comm rp,
      rows_union_assoc, rows_union_assoc]
  have ts := rows_disjoint_union_right.mpr ⟨tp, rows_disjoint_union_right.mpr ⟨ok.separate, tf⟩⟩
  have ps := rows_disjoint_union_right.mpr ⟨rows_disjoint_comm rp, pf⟩
  have arg : s.reg (primMap J S (auxReg J 1)) = x.head := by rw [primMap_arg, args]; rfl
  obtain ⟨p, wp, runP, outP, disP, book, timeP⟩ :=
    sweep_primary ok.primary ok.book (RegisterMap.gather (primMap J S) s)
      start ts ps rf ok.cleanClosure arg
  obtain ⟨v, run₁, heap₁, _, keep₁⟩ :=
    PolyNavAlloc.regMap_emb_runs _ (primMap J S) s runP
  have narg (k : Fin 16) (ne : k ≠ 4) : v.reg (saved J S k) = x.bank k :=
    (keep₁ _ (primMap_out J S k ne)).trans (args k)
  obtain ⟨h0, h11, h19⟩ := navMap_arg J S
  have a0 : v.reg (navMap J S (nR S 0)) = x.nav.nodes := h0 ▸ narg 7 (by decide)
  have a11 : v.reg (navMap J S (nR S 11)) = x.lineHead := h11 ▸ narg 8 (by decide)
  have a19 : v.reg (navMap J S (nR S 19)) = .nil := h19 ▸ narg 10 (by decide)
  obtain ⟨n, wn, runN, outN, timeN, _⟩ :=
    PolyNavAlloc.polyNavClear_runs S (RegisterMap.gather (navMap J S) v)
      (heap₁.trans outP) disP ok.scrubbed a0 a11 a19
  obtain ⟨w, run₂, heap₂, _, keep₂⟩ :=
    PolyNavAlloc.regMap_emb_runs _ (navMap J S) v runN
  have args' (k : Fin 16) (lt : k.val < 4) : w.reg (saved J S k) = x.bank k :=
    (keep₂ _ (navMap_out J S k lt)).trans (narg k (by omega))
  have book' : TicketRep12 x.layout.clean u.book (w.reg (ticketMap J S 0))
      (w.reg (ticketMap J S 16)) (w.reg (ticketMap J S 17)) (w.reg (ticketMap J S 23)) x.dir := by
    rw [show ticketMap J S 0 = saved J S 0 from rfl, show ticketMap J S 16 = saved J S 1 from rfl,
      show ticketMap J S 17 = saved J S 2 from rfl, show ticketMap J S 23 = saved J S 3 from rfl,
      args' 0 (by decide), args' 1 (by decide), args' 2 (by decide), args' 3 (by decide)]
    exact book
  obtain ⟨q, wt, runT, timeT, outT, _⟩ :=
    ticketClear12_runs (RegisterMap.gather (ticketMap J S) w) (heap₂.trans outN)
      (rows_disjoint_union_left.mp disP).1 book'
  obtain ⟨t, run₃, heap₃, _, keep₃⟩ :=
    PolyNavAlloc.regMap_emb_runs _ (ticketMap J S) w runT
  obtain ⟨pout, nout, tout⟩ := header_out J S
  have run := Routine.seq_runs (guard J S) run₁ (Routine.seq_runs (guard J S) run₂ run₃)
  obtain ⟨_, _, _, _, path⟩ := ok.primary.path
  have keys := path.info.2.2.2.1
  rw [Finmap.keys_union, keys, ← Finmap.keys_union] at timeN
  rw [keys] at timeT
  refine ⟨t, _, run.mono le_rfl ?_, heap₃.trans outT,
    (keep₃ _ tout).trans ((keep₂ _ nout).trans (keep₁ _ pout)), ?_⟩
  · have first : v.size ≤ s.size + 1 := run₁.output_size
    have second : w.size ≤ v.size := run₂.output_size
    exact max_le le_rfl (max_le first (second.trans first))
  · change wn ≤ (S.clearC + 30) * (x.owned.keys.card + 1) at timeN
    omega

end DCH.Unified.Bootstrap.Functor
