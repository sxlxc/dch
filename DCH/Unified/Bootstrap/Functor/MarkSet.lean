module

public import DCH.Unified.Bootstrap.Functor.ScanChain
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

open JoinDelete.Physical (Directory)

def MarkSet (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12) (live : Finset Point)
    (vs : List (Slot j)) (ps : List Point) (is : List ℕ) :=
  ∀ p ∈ b.domain, ∃ row, ts.lookup (tk (b.tag p)) = some row ∧
    (if p ∈ live then ∃ v ∈ vs, p ∈ v.live ∧ row 7 = .ptr (v.handle p) ∧ row 8 = .ptr v.addr ∧
         ∃ i, (p, i) ∈ ps.zip is ∧ row 9 = .ptr i
     else row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil)

variable {vs : List (Slot j)} {ps : List Point} {is : List ℕ} {m : Rows 12}
  {prev first last : Word} {live : Finset Point}

theorem zip_unique {α β : Type} {xs : List α} {ys : List β} {x : α} {i k : β}
    (nd : xs.Nodup) (hi : (x, i) ∈ xs.zip ys) (hk : (x, k) ∈ xs.zip ys) : i = k := by
  induction xs generalizing ys with
  | nil => simp at hi
  | cons a xs ih =>
    cases ys with
    | nil => simp at hi
    | cons b ys =>
      obtain ⟨out, tail⟩ := List.nodup_cons.mp nd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hi hk
      rcases hi with ⟨rfl, rfl⟩ | hi <;> rcases hk with ⟨h, rfl⟩ | hk
      · rfl
      · exact (out (List.of_mem_zip hk).1).elim
      · exact (out (h ▸ (List.of_mem_zip hi).1)).elim
      · exact ih tail hi hk

theorem MarkSet.realize (marks : MarkSet b dir.tkAddr ts live vs ps is)
    (book : TicketRep12 ts b rt cnt pow hd dir) (known : ∀ p ∈ ps, p ∈ b.domain)
    (eq : ps.toFinset = live) (nd : ps.Nodup)
    (chain : ScanChain (ticketDir b dir.tkAddr) m prev first last ps is)
    (clear : NoStrays (ticketDir b dir.tkAddr) ts ps) :
    ∃ clean, LivePath12 (ticketDir b dir.tkAddr) m ts prev first last ps is clean ∧ BlankMarks clean := by
  refine chain.realize (List.Nodup.map_on (fun p hp q hq =>
    ticket_injective book (known _ hp) (known _ hq)) nd) clear ?_
  intro p i mem
  have inList := (List.of_mem_zip mem).1
  have inBook := known _ inList
  obtain ⟨r, rd, mark⟩ := marks p inBook
  rw [ite_eq_left (eq ▸ List.mem_toFinset.mpr inList)] at mark
  obtain ⟨_, _, _, _, _, k, hk, ptr⟩ := mark
  obtain rfl := zip_unique nd mem hk
  obtain ⟨w, read, x, y, _⟩ := book.pointAt12 inBook
  obtain rfl := Option.some.inj (read.symm.trans rd)
  exact ⟨_, read, x, y, ptr⟩

theorem published_flatten (l : Layout j) (v : Slot j) :
    (published l v).flatten = v :: (pending l.ranks).flatten := by
  unfold published publishRanks
  rw [List.flatten_append, List.flatten_replicate_nil, List.nil_append]
  cases pending l.ranks <;> rfl

theorem sum_mass (rs : List (List (Slot j))) :
    (rs.map scanMass).sum = (rs.flatten.map Slot.weight).sum := by
  induction rs with
  | nil => rfl
  | cons v rs ih => rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, List.map_append, List.sum_append]; rfl

end DCH.Unified.Bootstrap.Functor
