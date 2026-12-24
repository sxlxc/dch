module

public import DCH.Hull.ChartBucketCharges
import Mathlib.Tactic

/-! Carry the endpoint catalog on a separate source of immutable keys, independent of the temporary packet and the page extent rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory (Valid Distinct)
open scoped Classical

variable {c : Config} {h k : Rows 6} {m b : Fleet} {epoch : Epoch} {q : Rows 6} {fb : Row} {i : ℕ}

namespace Support
open Batch (Edits Cell atExtra Extras)
open BucketMemory.Native.Historical (Endpoints Preserves)
open Sentinels.Symbolic.RecordKeys (Key names)
variable {e : Extras} {src : Rows 6} {d : Request}

def Catalog (c : Config) (h : Rows 6) (epoch : Epoch) (fb : Row) :=
  ∀i,epoch.db.links.canonical.owner i≠none → Endpoints c.registry c.extra fb c.tag h (names c.tag epoch.bounds) i

def Field (c : Config) (fb : Row) (l r : Word) (d : Request) (src : Rows 6) :=
  ∀v,d=some v → PairAt src fb c.tag l r (Key.named c.tag v.chunk.1) (Key.named c.tag v.chunk.2)

def Group (c : Config) (fb : Row) (l r : Word) (xs : Edits) (src : Rows 6) :=
  ∀x∈xs, Field c fb l r x.2 src

def Links (c : Config) (q src : Rows 6) (fb : Row) : Word → Edits → Prop
  | _,[] => True
  | w,(_,d)::xs =>
    ∃a b row chunk,w=.ptr a ∧ q.lookup a=some row ∧ row 4=.ptr b ∧ q.lookup b=some chunk ∧
      Field c fb (chunk 1) (chunk 2) d src ∧ Links c q src fb (row 0) xs

theorem Links.more {w xs} (old : Links c h src fb w xs) (read : Preserves h k) :
    Links c k src fb w xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b,row,chunk,ptr,rd,link,hit,keys,tail⟩ := old
    exact ⟨a,b,row,chunk,ptr,read _ _ rd,link,read _ _ hit,keys,ih tail⟩

theorem Links.head {w xs a b row chunk}
    (old : Links c h src fb w ((i,d)::xs)) (ptr : w=.ptr a)
    (rd : h.lookup a=some row) (link : row 4=.ptr b) (hit : h.lookup b=some chunk) :
    Field c fb (chunk 1) (chunk 2) d src ∧ Links c h src fb (row 0) xs := by
  obtain ⟨a',b',row',chunk',ptr',rd',link',hit',key,tail⟩ := old
  cases Word.ptr.inj (ptr.symm.trans ptr')
  cases Option.some.inj (rd.symm.trans rd')
  cases Word.ptr.inj (link.symm.trans link')
  cases Option.some.inj (hit.symm.trans hit')
  exact ⟨key,tail⟩

theorem Catalog.write {s t : Write.Mem} {n N : ℕ}
    (before : Catalog c src epoch fb)
    (done : Write.Completed N c s t m b epoch (written c epoch i d) i d n)
    (keys : Field c fb (s.reg (Write.aux 3)) (s.reg (Write.aux 4)) d src) :
    Catalog (Write.nextConfig c s i) src (written c epoch i d) fb := by
  intro j present
  rw [done.canonical] at present
  change Endpoints c.registry (Write.nextConfig c s i).extra fb c.tag src (names c.tag (bounds epoch i d)) j
  by_cases diff : j=i
  · subst j
    rw [Function.update_self] at present
    cases d with
    | none => exact (present rfl).elim
    | some v =>
      obtain ⟨x,y,left,right,lo,hi⟩ := keys v rfl
      refine ⟨x,y,?_,?_,?_,?_⟩
      · simp [Write.nextConfig,Config.publish,left]
      · simp [Write.nextConfig,Config.publish,right]
      · simpa [names,bounds] using lo
      · simpa [names,bounds] using hi
  · rw [Function.update_of_ne diff] at present
    obtain ⟨x,y,left,right,lo,hi⟩ := (before j present).keys
    refine ⟨x,y,?_,?_,?_,?_⟩
    · simp [Write.nextConfig,Config.publish,diff,left]
    · simp [Write.nextConfig,Config.publish,diff,right]
    · simpa [names,bounds,diff] using lo
    · simpa [names,bounds,diff] using hi

end Support

end DCH.Primal.Physical.ChartIndex.Buckets
