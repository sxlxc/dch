module

public import DCH.Parametric.ResidentRegistry
import Mathlib.Tactic

/-! One known-owner update reads the registered line and page payloads,
changes actual and settled ownership, and edits the live resident chart. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode Parametric
open Registry.Native (Directory Lane Kind loc)
open ResidentFleet (Slot)
open Incremental.ResidentBase (legal edited)
open scoped Classical
abbrev Mem := Store 39 6
abbrev Code := Script 39 6

def ownerAfter (erase : Bool) (u : ℕ) := if erase then none else some u
def preserve (erase : Bool) : Code := .seq (assign (.copy 1 14)) (if erase then assign (.clear 1) else .skip)
def saved (s : Mem) (erase : Bool) := if erase then (s.put 14 (s.reg 1)).put 1 .nil else s.put 14 (s.reg 1)
def arguments : Code := ops [.read 0 4 1,.read 0 5 2,.read 14 3 0]
def change (erase : Bool) : Routine 39 6 := .seq 13 ((preserve erase).code 13)
  (.seq 13 ((Registry.Native.edit .actual).bank 25) (.seq 13 (arguments.code 13) (SecondaryHeader.epochEdit erase)))

def area (c : Directory) (D : Finset ℕ) (m : ℕ→Slot) := ResidentFleet.region D m∪storage c

theorem descriptor_off (c : Directory) {r} (hr : r∈c.nodes.live) : c.nodes.address r∉c.areaAll := by
  have no (j : Registry.Native.Lane) :=
    Finset.disjoint_left.mp (c.separate j) (Finset.mem_image_of_mem c.nodes.address hr)
  simp only [Registry.Native.Directory.areaAll,Finset.mem_union,not_or]
  exact ⟨⟨no _,no _⟩,no _⟩

structure Change (s t : Mem) (erase : Bool) (c : Directory) (e : Registry.Native.Extra) (D : Finset ℕ)
    (page : ℕ→ℕ) (point : ℕ→Point) (links : Registry.State) (m b : ℕ→Slot) (u i k : ℕ) : Prop where
  run : (change erase).Runs s t k (s.size+7+6*(m (page u)).image.points.card)
  joint : Joint c e D page point t.heap (Registry.edit .actual links i (ownerAfter erase u)).ret b
  summary : ResidentCommands.summary b=ResidentCommands.advance (ResidentCommands.summary m) ⟨0,page u,point i,erase⟩
  frame : ResidentFleet.Frame s.heap t.heap (area c D m) (area c D b)
  headers : ∀r,(b r).header=(m r).header
  pages : ∀r∈D,t.heap.lookup r=s.heap.lookup r
  extents : ResidentCommands.sidecars s.heap t.heap D m
  other : ∀r,r≠page u → b r=m r
  descriptors : ∀r∈c.nodes.live,t.heap.lookup (c.nodes.address r)=s.heap.lookup (c.nodes.address r)
  price : k+ResidentFleet.assets D b≤ResidentFleet.assets D m+SecondaryHeader.epochPrice erase (m (page u)).image.points.card+180

theorem change_runs (s : Mem) {c e D page point links m u i} (old : Joint c e D page point s.heap links m)
    (head : Incidence.Ref.head u∈c.nodes.live) (line : Incidence.Ref.line i∈c.nodes.live) (erase : Bool)
    (ok : legal erase (point i) (m (page u)).image.points) (ptr : s.reg 0=.ptr (c.nodes.address (.line i)))
    (owner : s.reg 1=.ptr (c.nodes.address (.head u))) :
    ∃ t b k,Change s t erase c e D page point links m b u i k := by
  let d := ownerAfter erase u
  let a := saved s erase
  have entry : (preserve erase).exec s=some a := by cases erase <;> simp [preserve,saved,a,assign,Script.exec,Atom.exec,Assignment.eval,Store.put]
  have rootA : a.reg 0=s.reg 0 := by cases erase <;> rfl
  have destA : a.reg 1=Registry.Native.page c d := by cases erase with | false => exact owner | true => rfl
  have targetA : a.reg 14=s.reg 1 := by cases erase <;> rfl
  have sameA : a.heap=s.heap := by cases erase <;> rfl
  have room : Registry.Native.Room c d := by cases erase <;> simp [Registry.Native.Room,d,ownerAfter,head]
  let low := a.base (K:=25)
  have lheap : low.heap=s.heap := sameA
  obtain ⟨v,rg,at_,keys,foreign,reg0,_⟩ := Registry.Native.edit_runs (s:=low) .actual (lheap ▸ old.registry) line d room (rootA.trans ptr) destA
  let b := v.extend (a.extra (K:=25))
  have lift := (Registry.Native.edit .actual).bank_runs (a.extra (K:=25)) rg
  rw [Store.extend_base] at lift
  have keysB : b.heap.keys=s.heap.keys := keys.trans (congrArg Finmap.keys lheap)
  have ext_ (j) (hj : j∉c.areaAll) : b.heap.lookup j=s.heap.lookup j := (foreign _ hj).trans (congrArg (fun h => h.lookup j) lheap)
  have after_ := old.incidence at_ (old.closed.edit old.registry .actual line d room) ext_
  obtain ⟨l,lrd,x,y⟩ := after_.labels.points i line
  obtain ⟨h,hrd,page_⟩ := after_.labels.heads u head
  change b.heap.lookup (c.nodes.address (.line i))=some l at lrd
  change b.heap.lookup (c.nodes.address (.head u))=some h at hrd
  have atLine : b.reg 0=.ptr (c.nodes.address (.line i)) := reg0.trans (rootA.trans ptr)
  have atOwner : b.reg 14=.ptr (c.nodes.address (.head u)) := (Incremental.NeighborPayload.bank_high (K:=25) a v 14 (by decide)).trans (targetA.trans owner)
  let z := ((b.put 1 (.scalar (point i).1)).put 2 (.scalar (point i).2)).put 0 (.ptr (page u))
  have arg : arguments.exec b=some z := by simp [arguments,ops,Script.exec,Atom.exec,Store.put,z,atLine,atOwner,lrd,hrd,x,y,page_]
  have here := old.allocated _ head
  obtain ⟨t,w,k,run,new_,value,_,eq,rows,published,charge⟩ := SecondaryHeader.epochEdit_runs z (after_.fleet.slots _ here) erase (point i) ok rfl rfl rfl
  let m' := ResidentFleet.changed m (page u) w erase
  obtain ⟨healthy,fr⟩ := after_.fleet.update here new_ ⟨eq,rows⟩
  have result := after_.resident healthy fr
  have prefix_ : ResidentFleet.Frame s.heap b.heap (storage c) (storage c) :=
    ⟨by rw [keysB],fun j _ miss => ext_ j (fun hi => miss (Finset.mem_union_right _ hi))⟩
  have whole : ResidentFleet.Frame s.heap t.heap (area c D m) (area c D m') := by
    have f := prefix_.extend (ResidentFleet.region D m)
    rw [Finset.union_comm (storage c)] at f
    exact f.trans (fr.extend (storage c))
  have full := Routine.seq_runs 13 ((preserve erase).sound 13 entry).1
    (Routine.seq_runs 13 lift (Routine.seq_runs 13 (arguments.sound 13 arg).1 run))
  have bs : b.size=s.size := congrArg Finset.card keysB
  have pre : (preserve erase).cost≤3 := by cases erase <;> decide
  have asize : a.size=s.size := congrArg (fun h => h.keys.card) sameA
  have sum := ResidentFleet.assets_update D m here w erase
  have sameFleet (j) (hj : j∈D) (i) (hi : i∈(m j).region j) : b.heap.lookup i=s.heap.lookup i :=
    ext_ i (fun hx => Finset.disjoint_right.mp old.apart (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩) (Finset.mem_union_right _ hx))
  have away {j} (hj : j∈D) (ne : j≠page u) {i} (hi : i∈(m j).region j) : i∉SecondaryHeader.names (m (page u)).image (m (page u)).header :=
    fun hx => Finset.disjoint_left.mp (old.fleet.apart j hj _ here ne) hi (Finset.mem_insert_of_mem hx)
  refine ⟨t,m',k+147,⟨full.mono (by change _+1+(135+1+(6+1+k))≤_;omega) (by change max s.size (max a.size (max b.size (b.size+7+6*_)))≤_;omega),
    result,ResidentCommands.summary_changed m ⟨0,page u,point i,erase⟩ w value,whole,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j;by_cases hit : j=page u <;> simp [m',ResidentFleet.changed,hit]
  · intro j hj
    have member : j∈(m j).region j := Finset.mem_insert_self ..
    have keep := sameFleet _ hj _ member
    have live := ResidentFleet.slot_live (after_.fleet.slots _ hj) member
    apply Eq.trans (rows j live _) keep
    by_cases eq : j=page u
    · subst j
      have slot := old.fleet.slots _ here
      simpa [SecondaryHeader.names] using And.intro slot.distinct slot.resident_external
    · exact away hj eq member
  · intro j hj
    have member : (m j).header∈(m j).region j := by simp [ResidentFleet.Slot.region,SecondaryHeader.names]
    have keep := sameFleet _ hj _ member
    obtain ⟨row,rd,_⟩ := (old.fleet.slots _ hj).header
    by_cases eq : j=page u
    · subst j
      rw [published _ (keep.trans rd),rd];rfl
    · rw [(rows _ (ResidentFleet.slot_live (after_.fleet.slots _ hj) member) (away hj eq member)).trans keep]
  · intro j hj;exact Function.update_of_ne hj ..
  · intro r hr
    have member : c.nodes.address r∈storage c := loc_mem c hr none
    exact (fr.rows _ (storage_live after_.registry member)
      (Finset.disjoint_left.mp after_.apart member)).trans (ext_ _ (descriptor_off c hr))
  · change k+147+ResidentFleet.assets D (ResidentFleet.changed m (page u) w erase)≤_;omega

end DCH.IntervalTree.BucketMemory.Native
