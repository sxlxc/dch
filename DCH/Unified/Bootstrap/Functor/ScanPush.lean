module

public import DCH.Unified.Bootstrap.Functor.ReserveBack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {p : Point} {t : Mem J S} {out f m : Rows 12}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}
  {a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
    (x.layout.owned ∪ (x.rest ∪ f)) s}
  {pre todo : List (List (Slot j))} {used todoIds : List ℕ}

variable {e : u.data.frame.Addition p} {v : Slot j} {y : AddStore J}
  {part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a}



theorem ScanChain.push {d : JoinDelete.Physical.Directory} {m' : Rows 12}
    {first last : Word} {ps : List Point} {is : List ℕ} {cell anchor : ℕ}
    (h : ScanChain d m .nil first last ps is) (nd : is.Nodup)
    (new : m'.lookup cell = some (pairRow (.ptr (d.base p), first) .nil))
    (keep : ∀ i ∈ is, ∀ r, m.lookup i = some r → m'.lookup i = some
      (if i = backIndex anchor first then Function.update r 2 (.ptr cell) else r)) :
    ScanChain d m' .nil (.ptr cell) (if first = .nil then .ptr cell else last)
      (p :: ps) (cell :: is) := by
  refine .cons new rfl rfl ?_
  change ScanChain d m' (.ptr cell) first _ ps is
  cases h with
  | nil => exact .nil
  | @cons _ i row z zs js _ read tk _ tail =>
    have head := keep i List.mem_cons_self _ read
    simp only [backIndex, ite_true] at head
    simp only [reduceCtorEq, ite_false]
    refine .cons head ?_ (Function.update_self ..) ?_
    · simpa using tk
    · rw [Function.update_of_ne (by decide : (1 : Fin 12) ≠ 2)]
      apply tail.move
      intro k hk
      have ne : k ≠ i := fun e => (List.nodup_cons.mp nd).1 (e ▸ hk)
      obtain ⟨w, rd⟩ := Finmap.mem_iff.mp (tail.reverse.mem (List.mem_reverse.mpr hk))
      have eq := keep k (.tail _ hk) w rd
      simpa [backIndex, ne, rd] using eq

theorem Reserved.head {ticket} {site : AddSite m ts ticket} (res : Reserved s site)
    (ne : site.header ≠ backIndex site.anchor (site.row 0)) :
    ∃ w, (bookRows s site).lookup site.header = some w ∧
      w 0 = .ptr (cellAddr J s) ∧ w 1 = (if site.row 0 = .nil then .ptr (cellAddr J s) else site.row 1) ∧
      ∀ i : Fin 12, 2 ≤ i.val → w i = site.row i := by
  have mem := Finmap.mem_of_lookup_eq_some site.read
  have hd : site.header ≠ scratchAddr J s := fun e => res.dest (e ▸ mem)
  have hc : site.header ≠ cellAddr J s := fun e => res.cell (e ▸ mem)
  have old : (putField ((m.insert (scratchAddr J s) (fun _ => .nil)).insert (cellAddr J s)
      (pairRow (.ptr ticket, site.row 0) .nil)) site.header 0 (.ptr (cellAddr J s))).lookup site.header =
      some (Function.update site.row 0 (.ptr (cellAddr J s))) :=
    putField_read (by rw [Finmap.lookup_insert_of_ne _ hc, Finmap.lookup_insert_of_ne _ hd, site.read]) _ _
  unfold bookRows reserved linked backRows
  rcases site.next with nil | ⟨k, _, ptr⟩
  · rw [nil] at old ne ⊢
    simp only [ite_true, updateNeighbor, backIndex] at ne ⊢
    rw [putField_other ne]
    refine ⟨_, putField_read old _ _, rfl, rfl, ?_⟩
    intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [ptr] at old ne ⊢
    simp only [reduceCtorEq, ite_false, updateNeighbor, backIndex] at ne ⊢
    rw [putField_other ne]
    refine ⟨_, old, rfl, rfl, ?_⟩
    intro i hi
    rw [Function.update_of_ne (by omega)]

end DCH.Unified.Bootstrap.Functor
