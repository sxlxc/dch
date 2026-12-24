module

public import DCH.Unified.Bootstrap.Functor.ErasePort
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


def runAndCollect (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (replayCall J S) (collectRoots J S)

def addPrimary (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (addCall J S) (collectAdd J S)

def erasePrimary (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (eraseCall J S) (collectErase J S)

def addData (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (internPoint J S) (.seq (guard J S) (addPrimary J S)
    (.seq (guard J S) (lineStep J S) (runAndCollect J S)))

def eraseData (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (lookupPoint J S) (.seq (guard J S) (erasePrimary J S)
    (.seq (guard J S) ((remember J S).code (guard J S)) (runAndCollect J S)))

def epochInsert12 (J : PhysJoinDelete M) (S : PhysSecondary hp X) := epochStep (addData J S) 1
def epochDelete12 (J : PhysJoinDelete M) (S : PhysSecondary hp X) := epochStep (eraseData J S) 0

structure Sent (s t : Mem J S) (desk : EditStore) (anchor : Word) : Prop where
  first : t.reg (low J S (rX 2)) = desk.reg 45
  pool : t.reg (low J S (rY 2)) = desk.reg 5
  node : t.reg (low J S (rNode 2)) = s.reg (low J S (rNode 2))
  hdr : t.reg (header J S) = s.reg (header J S)
  addr : t.reg (ticketMap J S 18) = s.reg (ticketMap J S 18)
  flag : t.reg (ticketMap J S 25) = s.reg (ticketMap J S 25)
  anc : t.reg (saved J S 5) = anchor
  bank : ∀ k, k ≠ 5 → t.reg (saved J S k) = s.reg (saved J S k)

variable {s t z : Mem J S} {desk : EditStore}

theorem sent_of_collect {add : Bool} (prot : Protected s t)
    (first : z.reg (journalOutputs J S add 0) = desk.reg 45)
    (pool : z.reg (journalOutputs J S add 1) = desk.reg 5)
    {word : Word} (anc : z.reg (journalOutputs J S add 2) = word)
    (keep : ∀ k, k ≠ journalOutputs J S add 0 → k ≠ journalOutputs J S add 1 →
      k ≠ journalOutputs J S add 2 → z.reg k = t.reg k) :
    Sent s z desk (if add then word else s.reg (saved J S 5)) := by
  have same (i : Fin (Cabinet.R 2)) (hx : i ≠ rX 2) (hy : i ≠ rY 2)
      (ht : i ≠ rTmp 2) (hb : add = true → i ≠ rBank 2 5) : z.reg (low J S i) = s.reg (low J S i) := by
    refine (keep _ ((low J S).injective.ne hx) ((low J S).injective.ne hy) ?_).trans (prot _ (low_small _))
    change _ ≠ (if add then saved J S 5 else guard J S)
    split
    · exact (low J S).injective.ne (hb (by assumption))
    · exact (low J S).injective.ne ht
  have ticket (i : Fin TicketRegs) (hi : i = 18 ∨ i = 25) :
      z.reg (ticketMap J S i) = s.reg (ticketMap J S i) := by
    refine (keep _ ?_ ?_ ?_).trans (prot _ (ticket_small _))
    all_goals
      intro eq
      have bad := congrArg Fin.val eq
      rcases hi with rfl | rfl <;> cases add <;> norm_num [ticketMap, journalOutputs, outputs, triple, saved, low, route, rBank, rX, rY, guard, rTmp, Cabinet.R, TicketRegs] at bad
  refine ⟨first, pool, same _ (by decide) (by decide) (by decide) (fun _ => by decide),
    same _ (by decide) (by decide) (by decide) (fun _ => by decide),
    ticket _ (.inl rfl), ticket _ (.inr rfl), ?_, ?_⟩
  · split
    next h => subst add; exact anc
    next h => exact same _ (by decide) (by decide) (by decide) (fun e => (h e).elim)
  · intro k hk
    apply same <;> simp [Fin.ext_iff, rBank, rX, rY, rTmp] at * <;> omega

end DCH.Unified.Bootstrap.Functor
