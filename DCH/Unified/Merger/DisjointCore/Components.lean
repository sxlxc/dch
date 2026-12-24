module
public import DCH.Unified.Merger.DisjointCore.Chain
public import DCH.Unified.Merger.SplitterFast
public import DCH.Unified.Merger.TaggedBridgeSearch.RoundTrip
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open SplitterFast (fastSplitter)
open TaggedBridgeSearch

def Destructor.lift {n : ℕ} (d : Destructor n) : Destructor (n+1) where
  owns := d.owns
  code := d.code.bank 1
  rate := d.rate
  sound := by
    intro s h f rep eq sep
    obtain ⟨t,run,out⟩ := d.sound (s.base (K:=1)) rep eq sep
    have call := d.code.bank_runs (s.extra (K:=1)) run
    rw [Store.extend_base] at call
    exact ⟨_,call,out⟩

def tree : Destructor 31 where
  owns w h := ∃ xs c p, fastSplitter.closed w xs c p h
  code := fastSplitter.reclaim
  rate := fastSplitter.C
  sound := by
    rintro s h f ⟨xs,c,p,rep⟩ eq sep
    exact fastSplitter.reclaim_runs s rep eq sep

def search : Destructor 31 where
  owns w g := ∃ a tag A, PtrChainTagged g a tag A ∧ g.keys = chainKeys a A.length ∧
    w = cursor a A.length 0
  code := reclaimRoutine.bank 16
  rate := 7
  sound := by
    rintro s g f ⟨a,tag,A,hc,keys,start⟩ eq sep
    have live : PtrChainTagged s.heap a tag A :=
      ⟨hc.toLayout,fun i hi => by rw [eq]; exact leftRead (hc.nodeRow i hi)⟩
    obtain ⟨u,go,out,_⟩ := ptrChainTagged_reclaim_frame (s:=s.base (K:=16))
      live eq sep keys start
    have card : g.keys.card = A.length := by
      rw [keys,chainKeys,Finset.card_image_of_injOn,Finset.card_range]
      intro i hi j hj
      exact hc.injective i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have call := reclaimRoutine.bank_runs (s.extra (K:=16)) go
    rw [Store.extend_base] at call
    exact ⟨_,call.mono (by rw [card]; omega) le_rfl,out⟩

/-- Scalar caches, ray descriptions and owner records have no owning
outgoing links. Field nine is the nil terminator of a singleton. -/
def leaf : Destructor 31 := Fields.empty.chain 9

def bounds : Destructor 32 := (Fields.child 2 leaf .empty).chain 9

def sites : Destructor 33 :=
  (Fields.child 2 bounds (.child 3 bounds (.child 4 tree.lift (.child 5 leaf.lift .empty)))).chain 1

def locators : Destructor 33 := (Fields.child 2 leaf.lift .empty).chain 1

def rawShortcuts : Destructor 33 := Fields.empty.chain 2

def cutDestructor (n : ℕ) : Destructor (n+2) :=
  let point : Destructor (n+1) := Fields.empty.chain 9
  (Fields.child 0 point (.child 1 point .empty)).chain 2

def shortcuts : Destructor 33 := cutDestructor 31

/-- The hull and the reverse links are borrowed. Release each owner once,
keeping the locator and cache lanes alive until all consumers are gone. -/
def children : Fields 33 :=
  .child 4 sites (.child 5 sites (.child 6 shortcuts (.child 7 shortcuts
    (.child 2 search.lift.lift (.child 3 search.lift.lift
      (.child 0 locators (.child 1 locators .empty)))))))

def core : Destructor 34 := children.chain 9

def dispose : Routine 35 10 := .seq 0 (rCopy 9 0) core.code

theorem dispose_runs (s : Store 35 10) {h f : Heap}
    (own : core.owns (s.reg 9) h) (heap : s.heap = h ∪ f) (sep : h.Disjoint f) :
    ∃ t, dispose.Runs s t ((core.rate+2)*(1+h.keys.card)) s.size ∧ t.heap = f := by
  obtain ⟨t,go,out⟩ := core.sound (s.put 0 (s.reg 9)) (by simpa [Store.put] using own) heap sep
  refine ⟨t,(Routine.seq_runs 0 (rCopy_runs s 9 0) go).mono ?_ (max_le le_rfl le_rfl),out⟩
  rw [Nat.add_mul]
  omega

end DCH.Unified.Merger.DisjointCore
