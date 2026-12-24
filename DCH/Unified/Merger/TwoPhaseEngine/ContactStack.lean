module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open GuardWindowBridge Schedule CertRefine Fusion
variable {a b : Event} {h g : Heap} {r : Exact.Query} {events : List Event}

variable {job : BandJob} {S T : Finset Point} {H K : Finset Shortcut}
  {e d : EdgeEquality S T H} {x : Data} {sd : Bool} {tab : CandidateTable T}
  {raw : List (SiteBand S T H)} {zs : List SiteData} {blocks : List (HeldSegment S K tab)}
  {rel : SiteBand S T H → SiteData → Prop} {mode : BandJob → HeldSegment S K tab → Prop}
  {block : HeldSegment S K tab}

def PairRows (h : Heap) (q r : Exact.Query) (job : BandJob) :=
  ∃ i j k n, job.lo = descriptor false q i j ∧ job.hi = descriptor true r k n ∧
    h.lookup i = some (lineRow (reflected q i)) ∧ h.lookup j = some (boundRow job.lo) ∧
    h.lookup k = some (lineRow (reflected r k)) ∧ h.lookup n = some (boundRow job.hi)

theorem Pushed.extend (push : Pushed s t q r job g)
    (stack : CoalescingStack mode f rel s.heap (saved s (arg 3)) raw zs blocks) :
    ∃ base, Seed.Contains f base ∧ PairRows base q r job ∧
      CoalescingStack mode base rel g (saved s (arg 3)) raw zs blocks := by
  obtain ⟨k,n,i,j,fk,fn,fi,fj,hi,lo,eq⟩ := push.alloc
  let a := lineRow (reflected r k)
  let b := boundRow job.hi
  let c := lineRow (reflected q i)
  let d := boundRow job.lo
  have away (h g : Heap) (sub : Seed.Contains h g) (p : ℕ) (fr : p ∉ g) : p ∉ h := by
    intro mem
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mem
    exact fr (Finmap.mem_of_lookup_eq_some (sub _ _ lk))
  have one := stack.insert fk a
  have two := one.insert fn b
  have three := two.insert fi c
  have four := three.insert fj d
  have n1 := away _ _ stack.contains _ fk
  have n2 := away _ _ one.contains _ fn
  have n3 := away _ _ two.contains _ fi
  have n4 := away _ _ three.contains _ fj
  have first := Divide.include_insert n1 a
  have second := Divide.include_insert n2 b
  have third := Divide.include_insert n3 c
  have fourth := Divide.include_insert n4 d
  rw [eq]
  exact ⟨_,fun _ _ lk => fourth _ _ (third _ _ (second _ _ (first _ _ lk))),
    ⟨i,j,k,n,lo,hi,fourth _ _ (Finmap.lookup_insert _),Finmap.lookup_insert _,
      fourth _ _ (third _ _ (second _ _ (Finmap.lookup_insert _))),
      fourth _ _ (third _ _ (Finmap.lookup_insert _))⟩,four⟩

theorem changeMode {newMode : BandJob → HeldSegment S K tab → Prop} {w : Word}
    (stack : CoalescingStack mode f rel h w raw zs blocks)
    (move : ∀ j b, mode j b → newMode j b) :
    CoalescingStack newMode f rel h w raw zs blocks := by
  induction stack with
  | nil => exact .nil
  | ordinary _ cell model fresh ih => exact .ordinary ih cell model fresh
  | skip _ rows ih => exact .skip ih rows
  | pair _ rows ready ends ih => exact .pair ih rows (move _ _ ready) ends

theorem Pushed.stack (push : Pushed s t q r job g)
    (stack : CoalescingStack (fun j b => Second.Pinned.Ready j f x sd τ b) f rel
      s.heap (saved s (arg 3)) raw zs blocks)
    (ready : ∀ base, Seed.Contains f base → PairRows base q r job →
      Second.Pinned.Ready job base x sd τ block)
    (ends : Seeding.columns block = (e.point.1,d.point.1)) :
    ∃ base, Seed.Contains f base ∧ PairRows base q r job ∧
      CoalescingStack (fun j b => Second.Pinned.Ready j base x sd τ b) base rel
        t.heap (saved t (arg 3)) (.reversed (.equality e) (.equality d)::raw) zs (block::blocks) := by
  obtain ⟨base,inc,rows,old⟩ := push.extend stack
  have prior := changeMode (newMode:=fun j b => Second.Pinned.Ready j base x sd τ b)
    old (fun _ _ ok => ok.mono inc)
  exact ⟨base,inc,rows,.pair prior (push.batch e d) (ready base inc rows) ends⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
