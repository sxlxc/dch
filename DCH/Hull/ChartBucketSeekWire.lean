module

public import DCH.Hull.ChartBucketSeekTable
import Mathlib.Tactic

/-! Derive the child stream accepted by the native parent packer.
The receipt of every old descriptor and the receipt of the freshly
allocated descriptor are checked on the same retained heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves)
open NavigationChildren (Cell)
open PairPage (Named Child)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Ref)
open scoped Classical

def Wire (c : Config) (h : Rows 6) (fb : Row) (slot : Named→ℕ) (d : ℕ) (e : Entry) :=
  Ref (Locate.addr c 0) (Arena.project h) (.tip e) d ∧
  Bounds (Locate.addr c 0) slot fb c.tag (Arena.project h) e

variable {c post : Config} {h k q : Rows 6} {fb : Row} {keys : ℕ→ℕ} {p : Cell} {e : Entry}
    {d : ℕ} {x : Leaf} {epoch : Epoch}

theorem descriptor {a b r} (x : HierarchySeekMachine.Held (Arena.project h) r 3 (.ptr a))
    (y : HierarchySeekMachine.Held (Arena.project h) r 3 (.ptr b)) : a=b := by
  obtain ⟨v,rd,left⟩ := x
  obtain ⟨w,hit,right⟩ := y
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  exact Word.ptr.inj (left.symm.trans right)

theorem wire_of_bound {slot : Named→ℕ}
    (bound : Bounds (Locate.addr post 0) slot fb post.tag (Arena.project h) e)
    (tag : HierarchySeekMachine.Held (Arena.project h) (post.page e.data.1) 3 (.ptr d)) :
    Wire post h fb slot d e := by
  obtain ⟨r,j,rd,link,ref⟩ := bound.indexed _ List.mem_cons_self
  obtain rfl := descriptor (b:=j) tag ⟨r,rd,link⟩
  exact ⟨ref,bound⟩

def slots (keys : ℕ→ℕ) (index loc : ℕ) : Named→ℕ :=
  fun y => if y.1=index then loc else keys y.1

structure Extension (c post : Config) (h k : Rows 6) (i : ℕ) : Prop where
  tags : post.tag=c.tag
  here : ∀j,c.active j → post.page j=c.page j
  blank : ¬c.active i
  keep : Preserves h k

theorem extend {i l : ℕ} (ext_ : Extension c post h k i) (member : Located c h fb keys p e) :
    Wire post k fb (slots keys i l) p.descriptor e := by
  obtain ⟨y,rfl,seat,tag⟩ := member
  have address := ext_.here y.1 seat.live
  have ne : y.1≠i := fun eq => ext_.blank (eq ▸ seat.live)
  have inSlot : slots keys i l (PairPage.name c y)=keys y.1 := by simp [slots,PairPage.name,treeNamed,ne]
  apply wire_of_bound
  · rw [ext_.tags]
    exact (seat.mono ext_.keep).tip _ _ address inSlot
  · change HierarchySeekMachine.Held _ (post.page y.1) _ _
    rw [address]
    exact tag.mono (NavigationSpliceRepack.projected ext_.keep)

theorem extend_list {i l : ℕ} {cs : List Cell} {entries}
    (ext_ : Extension c post h k i) (old : List.Forall₂ (Located c h fb keys) cs entries) :
    List.Forall₂ (Wire post k fb (slots keys i l)) (cs.map Cell.descriptor) entries := by
  induction old with
  | nil => exact .nil
  | cons a _ ih => exact .cons (extend ext_ a) ih

theorem new_wire {l i} (tag : post.tag=c.tag) (x : Leaf)
    (use : LeafPage.Available c.tag fb k x (post.page i) l)
    (old : Preserves k h)
    (read : HierarchySeekMachine.Held (Arena.project h) (post.page i) 3 (.ptr d)) :
    Wire post k fb (slots keys i l) d (PairPage.item c (i,x)) := by
  have bound : Bounds (Locate.addr post 0) (slots keys i l) fb post.tag
      (Arena.project k) (PairPage.item c (i,x)) := by
    rw [tag]
    exact use.bound _ _ (PairPage.name c (i,x)) rfl (by simp [slots,PairPage.name,treeNamed])
  obtain ⟨r,j,rd,link,ref⟩ := bound.indexed _ List.mem_cons_self
  obtain rfl := descriptor (b:=j) read ⟨r,NavigationSpliceRepack.projected old _ _ rd,link⟩
  exact ⟨ref,bound⟩

theorem owner {i} (ext_ : Extension c post h k i) (member : Located c h fb keys p e) {addr}
    (eq : e.data.1=addr)
    (read : HierarchySeekMachine.Held (Arena.project k) (post.page addr) 3 (.ptr d)) :
    p.descriptor=d := by
  obtain ⟨y,rfl,seat,ptr⟩ := member
  change y.1=addr at eq
  rw [←eq,ext_.here _ seat.live] at read
  exact descriptor (ptr.mono (NavigationSpliceRepack.projected ext_.keep)) read

def left (o : Ordering) (e n : Entry) := if o=.lt then n else e
def right (o : Ordering) (e n : Entry) := if o=.lt then e else n

theorem wire_both {slot : Named→ℕ} {n : Entry} {r : ℕ} (o : Ordering) (old : Wire c h fb slot d e)
    (made : Wire c h fb slot r n) : Wire c h fb slot (older o d r) (left o e n) ∧
      Wire c h fb slot (newer o d r) (right o e n) := by
  by_cases hit : o=.lt <;> simp [older,newer,left,right,hit,old,made]

theorem wire_parts {slot : Named→ℕ} {ds : List ℕ} {entries : List Entry}
    (ready : List.Forall₂ (Wire c h fb slot) ds entries) :
    List.Forall₂ (fun d e => Ref (Locate.addr c 0) (Arena.project h) (.tip e) d) ds entries ∧
    ∀e∈entries,Bounds (Locate.addr c 0) slot fb c.tag (Arena.project h) e := by
  induction ready with
  | nil => exact ⟨.nil,by simp⟩
  | cons head _ ih =>
    refine ⟨.cons head.1 ih.1,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · exact head.2
    · exact ih.2 _ mem

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
