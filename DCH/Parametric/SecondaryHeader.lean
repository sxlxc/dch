module

public import DCH.Incremental.BaseOperations
import Mathlib.Tactic

/-! A stable header for one secondary heap within a hierarchy page.
The page's vertical and contact slots both point to the header. It holds
the mutable root, the ownership list, and the input list. Field three
points to the extent descriptor. Field four counts insertions and field
five points to the navigation arena. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.SecondaryHeader
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open Incremental.ResidentBase (Image Stored)
open scoped Classical
abbrev Mem := Store 39 6
abbrev Code := Script 39 6

def Header (row : Fin 6→Word) (v : Image) (history : ℕ) :=
  row 0=v.root ∧ row 1=v.head ∧ row 2=v.list ∧ row 4=.scalar history

structure At (h : Rows 6) (resident address : ℕ) (v : Image) (history : ℕ) : Prop where
  ports : ∃ row,h.lookup resident=some row ∧ row 1=.ptr address ∧ row 2=.ptr address
  header : ∃ row,h.lookup address=some row ∧ Header row v history
  state : Stored h v
  distinct : resident≠address
  resident_external : resident∉v.rows
  header_external : address∉v.rows
  count : v.points.card≤history

def names (v : Image) (address : ℕ) := insert address v.rows

theorem At.size {h r a v n} (rep : At h r a v n) : (names v a).card≤1+7*v.points.card := by
  rw [names,Finset.card_insert_of_notMem rep.header_external]
  have bound := rep.state.space;omega

def enter : Code := ops [.assignment (.copy 0 38),.read 0 1 37,.read 37 0 0,.read 37 1 26,.read 37 2 30,.assignment (.clear 29)]

def opened (s : Mem) (r a : ℕ) (v : Image) :=
  (((((s.put 38 (.ptr r)).put 37 (.ptr a)).put 0 v.root).put 26 v.head).put 30 v.list).put 29 .nil

theorem enter_exec {s : Mem} {r a v n} (rep : At s.heap r a v n) (ptr : s.reg 0=.ptr r) :
    enter.exec s=some (opened s r a v) := by
  obtain ⟨page,rd,link,_⟩ := rep.ports
  obtain ⟨row,lk,rt,hd,first,_⟩ := rep.header
  simp [enter,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,rd,link,lk,rt,hd,first,opened]

def initial (r : Fin 6→Word) (a : ℕ) := Function.update (Function.update r 1 (.ptr a)) 2 (.ptr a)
def blank : Fin 6→Word := Function.update (fun _ => Word.nil) 4 (.scalar 0)

def attach : Code := ops [.assignment (.constant 0 36),.write 37 4 36,.write 0 1 37,.write 0 2 37]
def create : Routine 39 6 := .seq 0 (Arena.blankPtr (R:=35) (F:=4) 37) (attach.code 0)

theorem create_full_runs (s : Mem) {r row} (ptr : s.reg 0=.ptr r) (live : s.heap.lookup r=some row) :
    ∃ t a,create.Runs s t 10 (s.size+1) ∧ At t.heap r a Incremental.ResidentBase.emptyImage 0 ∧
      t.reg 0=.ptr r ∧ t.reg 37=.ptr a ∧ t.heap.lookup r=some (initial row a) ∧ a∉s.heap.keys ∧
      (∀i,i≠r → i≠a → t.heap.lookup i=s.heap.lookup i) ∧
      t.heap.lookup a=some blank ∧ t.heap.keys=insert a s.heap.keys ∧ t.size=s.size+1 ∧
      ∀j : Fin 39,j≠36 → j≠37 → t.reg j=s.reg j := by
  let a := s.heap.keys.sup Nat.succ
  let b : Mem := ⟨Function.update s.reg 37 (.ptr a),s.heap.insert a (fun _ => .nil)⟩
  let t : Mem := ⟨Function.update b.reg 36 (.scalar 0),(s.heap.insert a blank).insert r (initial row a)⟩
  have old := Finmap.mem_of_lookup_eq_some live
  have fresh : a∉s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have ne : r≠a := fun eq => fresh (eq ▸ old)
  have alloc := Arena.blankPtr_runs (R:=35) (F:=4) s 37
  have ev : attach.exec b=some t := by
    simp [attach,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,b,t,initial,blank,ptr,Finmap.lookup_insert_of_ne _ ne,live]
  have cap : b.size≤s.size+1 := alloc.output_size
  have whole := Routine.seq_runs 0 alloc (attach.sound 0 ev).1
  have hdr : t.heap.lookup a=some blank := (Finmap.lookup_insert_of_ne _ ne.symm).trans (Finmap.lookup_insert _)
  refine ⟨t,a,whole.mono (by decide) (max_le le_rfl cap),⟨⟨_,Finmap.lookup_insert _,rfl,rfl⟩,
    ⟨blank,hdr,rfl,rfl,rfl,by simp [blank]⟩,Stored.empty _,ne,?_,?_,?_⟩,ptr,rfl,Finmap.lookup_insert _,fresh,?_,hdr,?_,?_,?_⟩
  · simp [Image.rows,Incremental.ResidentBase.emptyImage,Incremental.ResidentBase.emptyChart,Incremental.ResidentBase.footprint]
  · simp [Image.rows,Incremental.ResidentBase.emptyImage,Incremental.ResidentBase.emptyChart,Incremental.ResidentBase.footprint]
  · simp [Image.points,Incremental.ResidentBase.emptyImage]
  · intro i first second
    exact (Finmap.lookup_insert_of_ne _ first).trans (Finmap.lookup_insert_of_ne _ second)
  · ext j;by_cases eq : j=r
    · subst j;simp [t,Finmap.mem_keys,Finmap.mem_of_lookup_eq_some live]
    · simp [t,Finmap.mem_keys,eq]
  · have keys : t.heap.keys=insert a s.heap.keys := by
      ext j;by_cases eq : j=r
      · subst j;simp [t,Finmap.mem_keys,Finmap.mem_of_lookup_eq_some live]
      · simp [t,Finmap.mem_keys,eq]
    change t.heap.keys.card=s.heap.keys.card+1
    rw [keys,Finset.card_insert_of_notMem fresh]
  · intro j m n;simp [t,b,Function.update_of_ne,m,n]

theorem create_runs (s : Mem) {r row} (ptr : s.reg 0=.ptr r) (live : s.heap.lookup r=some row) :
    ∃ t a,create.Runs s t 10 (s.size+1) ∧ At t.heap r a Incremental.ResidentBase.emptyImage 0 ∧
      t.reg 0=.ptr r ∧ t.reg 37=.ptr a ∧ t.heap.lookup r=some (initial row a) ∧ a∉s.heap.keys ∧
      (∀i,i≠r → i≠a → t.heap.lookup i=s.heap.lookup i) := by
  obtain ⟨t,a,run,rep,ptr',root,read,fresh,frame,_⟩ := create_full_runs s ptr live
  exact ⟨t,a,run,rep,ptr',root,read,fresh,frame⟩

end DCH.Parametric.SecondaryHeader
