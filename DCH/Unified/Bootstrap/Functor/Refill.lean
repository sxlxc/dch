module

public import DCH.Unified.Bootstrap.Functor.Update
import Mathlib.Tactic

/-! Run the new epoch on the detached scan, release its rows and restore
the public insertion count in the attached header. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open Reload (cursor)

variable {space step n r a : ℕ} {P : Code J S} {old frame scan : Rows 12}

def refill (P : Code J S) : WideCode J S :=
  .seq (cursor _ 7) (Reload.reload (ports J S) P) (stamp _).code

theorem refill_runs (mon : Monotone D) (ins : Inserts J S cp space step P)
    (big : 256 ≤ j) (fits : u.data.count ≤ n) (edge : n = 2^(j+1))
    (link : Attached frame r a) (s : Wide J S) (ready : Restarted J S cp u r a old frame scan s) :
    let z := (updates M hp mon).rebuild u big n fits edge
    ∃ t b final work, (refill P).Runs s t (work + 4 * u.data.scan.ret.length + 5)
      (reloadSpace J S space * (1 + n) + (u.data.scan.ret.length + frame.keys.card)) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ Active J S cp z.ret n final t.heap r a b ∧
      Preserved a old b ∧ FunctorEpoch.Reload ((step + 11) * (j+1+1)) u.data.scan.ret
        (seedBalance M S cp (j+1)) final work := by
  have next : 256 ≤ j+1 := big.trans (Nat.le_succ _)
  have once := reload_step (r := r) (a := a) (frame := scan ∪ frame) (old := old) mon ins next edge
  have framed := reload_frame (old := old) (cp := cp) (J := J) (S := S) (space := space) link ready.sep edge
  obtain ⟨v, final, work, run, post, value, addr, reload⟩ := Reload.boundary_runs
    (A := updates M hp mon) u big n fits edge once framed s ready.seed ready.node ready.nil ready.head ready.list
  have hist : v.reg (cursor _ 5) = .scalar n := (value.trans ready.edge).trans (by rw [edge])
  obtain ⟨t, b, stampRun, out, dis, ok, keep⟩ := stamp_runs v post (addr.trans ready.hdr) hist
  have paid := reload_price reload (price' := (step + 11) * (j+1+1)) (by rw [Nat.add_mul]; omega)
  have go := Routine.seq_runs (cursor _ 7) run stampRun
  have size := run.output_size
  rw [rows_union_card ready.sep, ready.rows] at go size
  exact ⟨t, b, final, work, go.mono le_rfl (max_le le_rfl size), out, dis, ok, keep, paid⟩

end DCH.Unified.Bootstrap.Functor
