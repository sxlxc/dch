module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RayBit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp SymbolicApply

def link (back : Bool) : Fin 10 := if back then 3 else 1
def outer (back : Bool) : Fin 10 := if back then 8 else 7
def boundField (back : Bool) : Fin 10 := if back then 3 else 2

inductive Path (f : Heap) (back : Bool) (stop : Word) : Word → List TaggedPoint → Prop
  | done : Path f back stop stop []
  | step {i a : ℕ} {r : TieBookWrapper.Row} {v : TaggedPoint} {vs : List TaggedPoint}
      (ne : Word.ptr i ≠ stop) (lk : f.lookup i = some r)
      (pay : RayBit.Payload f back r a) (pt : TaggedPointRow f a v)
      (tail : Path f back stop (r (link back)) vs) : Path f back stop (.ptr i) (v::vs)

variable {f : Heap} {back : Bool} {stop cur : Word} {xs ys : List TaggedPoint}

theorem Path.unique_length (a : Path f back stop cur xs) (b : Path f back stop cur ys) :
    xs.length = ys.length := by
  induction a generalizing ys with
  | done =>
    cases b with
    | done => rfl
    | step ne => exact (ne rfl).elim
  | step ne lk _ _ _ ih =>
    cases b with
    | done => exact (ne rfl).elim
    | step _ rd _ _ tail =>
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      exact congrArg Nat.succ (ih tail)

def distance (f : Heap) (back : Bool) (stop cur : Word) : ℕ :=
  if h : ∃ vs, Path f back stop cur vs then h.choose.length else 0

theorem Path.measure (a : Path f back stop cur xs) : distance f back stop cur = xs.length := by
  have h := Exists.intro xs a
  rw [distance,dite_eq_left h]
  exact h.choose_spec.unique_length a

theorem Path.decrease {i a : ℕ} {r : TieBookWrapper.Row} {v : TaggedPoint}
    (ne : Word.ptr i ≠ stop) (lk : f.lookup i = some r)
    (pay : RayBit.Payload f back r a) (pt : TaggedPointRow f a v)
    (tail : Path f back stop (r (link back)) xs) :
    distance f back stop (r (link back)) + 1 = distance f back stop (.ptr i) := by
  rw [tail.measure,(Path.step ne lk pay pt tail).measure,List.length_cons]

theorem Path.partition (a : Path f back stop cur (xs ++ ys)) :
    ∃ mid, Path f back mid cur xs ∧ Path f back stop mid ys ∧
      distance f back mid cur + distance f back stop mid = distance f back stop cur := by
  induction xs generalizing cur with
  | nil => exact ⟨cur,.done,a,by rw [(Path.done (f:=f) (back:=back) (stop:=cur)).measure];simp⟩
  | cons x xs ih =>
    cases a with
    | @step i _ _ _ _ ne lk pay pt tail =>
      obtain ⟨mid,l,r,_⟩ := ih tail
      have diff : Word.ptr i ≠ mid := by
        intro e
        have full := Path.step ne lk pay pt tail
        rw [e] at full
        have := full.unique_length r
        simp at this;omega
      have left := Path.step diff lk pay pt l
      exact ⟨mid,left,r,by rw [left.measure,r.measure,(Path.step ne lk pay pt tail).measure]
                           simp;omega⟩

def field (f : Heap) (i : ℕ) (j : Fin 10) : Word :=
  ((f.lookup i).map fun r => r j).getD .nil

/-- A directed site uses the link and the exclusive stop from the same end. -/
def sliceLen (f : Heap) (site : Bool × SiteData) :=
  distance f site.1 (field f (boundary site.2 site.1).addr 3)
    (field f site.2.addr (outer site.1))

theorem sliceLen_eq {z : SiteData} {p q l r w : Word}
    (head : f.lookup z.addr = some (siteRow z p q l r w))
    (bound : f.lookup (boundary z back).addr = some (boundRow (boundary z back) stop))
    (path : Path f back stop (if back then r else l) xs) :
    sliceLen f (back,z) = xs.length := by
  cases back <;> simp only [sliceLen,field,head,bound] <;> exact path.measure

end DCH.Unified.Merger.DisjointCoreTwoPhase
