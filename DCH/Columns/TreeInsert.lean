module

public import DCH.Columns.TreeInsertModel
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Complete a red-black key insertion on the pointer machine. The code
reads the keys through stable payload handles, reverses the search path,
commits the slot and restores the tree in place. Only insertion at a
previously missing key allocates a record. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def beginInsert : Code :=
  .seq (ops [.assignment (.clear 4),.assignment (.clear 12),.assignment (.clear 15)])
    (.branch (.equal 0 15) (assign (.clear 7)) (load 0 0 7))

def initialized (s : Mem) (t : Tree) :=
  (((s.put 4 .nil).put 12 .nil).put 15 .nil).put 7 (colorWord t.isRed)

theorem begin_exec (s : Mem) (t : Tree) (stored : Stored s.heap t) (ptr : s.reg 0=root t) :
    beginInsert.exec s=some (initialized s t) := by
  cases stored with
  | nil => simp [beginInsert,ops,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,ptr,root,
      initialized,Store.put,isRed,colorWord]
  | node read _ _ => simp [beginInsert,ops,load,Script.exec,Atom.exec,Assignment.eval,Comparison.target,ptr,root,
      read,record,IntervalTree.BTree.Addressed.DirectoryMachine.row,initialized,Store.put,isRed]

def finishRoot : Code := .branch (.equal 7 15) .skip (paint black)
def finalTree (c : RBColor) (t : Tree) := match c with | red => painted black t | black => t

theorem finish_exec (s : Mem) (t : Tree) (c : RBColor) (ptr : s.reg 0=root t) (head : s.reg 7=colorWord c)
    (null : s.reg 15=.nil) (rep : Stored s.heap t) (sep : Separate t) :
    ∃ u, finishRoot.exec s=some u ∧ u.reg 0=root (finalTree c t) ∧ Stored u.heap (finalTree c t) ∧
      Separate (finalTree c t) ∧ (∀ i∉names t,u.heap.lookup i=s.heap.lookup i) := by
  cases c with
  | black => exact ⟨s,by simp [finishRoot,Script.exec,Comparison.target,head,null,colorWord],ptr,rep,sep,fun _ _ => rfl⟩
  | red =>
    obtain ⟨u,ev,rt,ok,_,frame⟩ := (paint_rewrite black t).exec s rep sep ptr
    exact ⟨u,by simp [finishRoot,Script.exec,Comparison.target,head,null,colorWord,ev],rt,ok,
      (paint_rewrite black t).separate sep,frame⟩

variable {β : Type} [LinearOrder β]

def changed (t : Tree) (p : Entry) (key : Word → β) :=
  let z := locate key (key p.data) t []
  finalTree t.isRed (recover z.2 (placed p z.1))

theorem contents_changed (read : Word → α) (key : α → β) (t : Tree) (p : Entry) :
    contents read (changed t p (key ∘ read))=(contents read t).insert (compareOn key) (read p.data) := by
  have spec := insertion_path read key p t []
  change contents read _=(contents read t).ins (compareOn key) (read p.data) at spec
  have paint (u : Tree) : contents read (painted black u)=(contents read u).setBlack := by cases u <;> rfl
  have col : (contents read t).isRed=t.isRed := by cases t <;> rfl
  unfold changed RBNode.insert
  rw [col]
  cases c : t.isRed <;> simp [finalTree,paint,spec]

private theorem all_balance (P : α → Prop) (l r : RBNode α) (x : α)
    (hl : l.All P) (hx : P x) (hr : r.All P) :
    (balance1 l x r).All P ∧ (balance2 l x r).All P := by
  have fromList (z : RBNode α) (eq : z.toList=l.toList++x::r.toList) : z.All P := by
    apply All_def.mpr
    intro v hv
    have mem := RBNode.mem_toList.mpr hv
    rw [eq] at mem
    rcases List.mem_append.mp mem with left | right
    · exact All_def.mp hl _ (RBNode.mem_toList.mp left)
    · rcases List.mem_cons.mp right with rfl | sub
      · exact hx
      · exact All_def.mp hr _ (RBNode.mem_toList.mp sub)
  exact ⟨fromList _ balance1_toList,fromList _ balance2_toList⟩

private theorem all_insert {α : Type*} (P : α → Prop) (cmp : α → α → Ordering) (t : RBNode α) (p : α)
    (hp : P p) (ht : t.All P) : (t.insert cmp p).All P := by
  have go : (t.ins cmp p).All P := by
    induction t with
    | nil => exact ⟨hp,trivial,trivial⟩
    | node c l v r il ir =>
      obtain ⟨hv,hl,hr⟩ := ht
      specialize il hl
      specialize ir hr
      cases c <;> cases eq : cmp p v <;> simp only [ins,eq] <;>
        first | exact ⟨hp,hl,hr⟩ | exact ⟨hv,il,hr⟩ | exact ⟨hv,hl,ir⟩ |
          exact (all_balance P _ _ _ il hv hr).1 | exact (all_balance P _ _ _ hl hv ir).2
  unfold RBNode.insert
  cases t.isRed with
  | black => exact go
  | red => cases e : t.ins cmp p <;> rw [e] at go <;> exact go

theorem references_changed {ids : Finset ℕ} {t : Tree} (h : References ids t) (p : Entry)
    (ptr : ∃ i∈ids, p.data=.ptr i) (key : Word → β) : References ids (changed t p key) := by
  let P := fun w : Word => ∃ i∈ids,w=.ptr i
  have equiv (a : Tree) : References ids a ↔ (contents id a).All P := by
    induction a with
    | nil => rfl
    | node c l v r il ir =>
      change (P v.data ∧ References ids l ∧ References ids r) ↔
        (P v.data ∧ (contents id l).All P ∧ (contents id r).All P)
      rw [←il,←ir]
  apply (equiv _).mpr
  rw [show contents id (changed t p key)=(contents id t).insert (compareOn key) p.data from contents_changed id key t p]
  exact all_insert P _ _ _ ptr ((equiv t).mp h)


namespace Probe
variable (P : Probe β)
def insertion : Routine 16 4 := .seq 0 (beginInsert.code 0) (.seq 0 P.descent
  (.seq 0 putSlot (.seq 0 unwind (finishRoot.code 0))))

def insertionRate := beginInsert.cost+P.body.cost+returnBody.cost+(mark 4).cost+finishRoot.cost+24

structure Index (key : Word → β) (ids : Finset ℕ) (h : Heap 4) (t : Tree) : Prop where
  stored : Stored h t
  separate : Separate t
  table : P.Table h ids key
  references : References ids t
  disjoint : Disjoint ids (names t)

/-- Register zero supplies the root, five the new payload handle, and six
its scalar key. The output is ready for another operation on the same table. -/
theorem insertion_runs {key : Word → β} {ids t} (s : Mem) (index : P.Index key ids s.heap t)
    (ptr : s.reg 0=root t) (new_ : ∃ i ∈ ids,s.reg 5=.ptr i) (input : P.arg (s.reg 6) (s.reg 13) (key (s.reg 5))) :
    ∃ u p, p.data=s.reg 5 ∧ P.insertion.Runs s u (P.insertionRate*(t.depth+1)) (s.size+1) ∧
      u.reg 0=root (changed t p key) ∧ P.Index key ids u.heap (changed t p key) ∧
      (∀ i ∉ names t, i ∈ s.heap.keys → u.heap.lookup i=s.heap.lookup i) ∧
      (∀ i ∉ names t, i ∈ s.heap.keys → i∉names (changed t p key)) := by
  let initial := initialized s t
  let z := locate key (key (s.reg 5)) t []
  obtain ⟨m,down,search⟩ := P.descent_runs initial t [] (key (s.reg 5)) key ids index.table index.references
    index.disjoint index.stored index.separate (by simp [stackNames]) .nil ptr input rfl rfl
  let p := newRoot m
  have pdata : p.data=s.reg 5 := search.saved 5 (by decide) (by decide) (by decide)
  have null : m.reg 15=.nil := search.saved 15 (by decide) (by decide) (by decide)
  obtain ⟨b,put_,publish⟩ := slot_runs m z.1 z.2 search.frames search.tree search.separate search.apart search.root null
  obtain ⟨w,up,rt,store,sep,returned,saved⟩ := unwind_runs b publish.frames (placed p z.1) publish.tree
    publish.separate publish.apart publish.head publish.root
  have prev (j : Fin 16) (lo : 5≤j.val) (n9 : j≠9) (n10 : j≠10) (n11 : j≠11) (n12 : j≠12) :
      w.reg j=initial.reg j :=
    (saved _ lo n10 n11).trans ((publish.saved _ (by omega)).trans (search.saved _ lo n9 n12))
  let raw := recover z.2 (placed p z.1)
  obtain ⟨u,ev,root',idx,sep',endFrame⟩ := finish_exec w raw t.isRed rt (prev 7 (by decide) (by decide) (by decide) (by decide) (by decide))
    (prev 15 (by decide) (by decide) (by decide) (by decide) (by decide)) store sep
  have done_ : changed t p key=finalTree t.isRed raw := by
    change finalTree _ (recover (locate key (key p.data) t []).2 (placed p (locate key (key p.data) t []).1))=_
    rw [pdata]
  have szM : m.size=s.size := search.size
  have szB : b.size≤s.size+1 := publish.retained.trans (Nat.add_le_add_right szM.le _)
  have szW := up.output_size
  have stackBound : z.2.length≤t.depth := by simpa [z] using locate_depth key (key (s.reg 5)) t []
  have initialNames : stackNames z.2∪names z.1=names t := by simpa only [stackNames,Finset.empty_union] using locate_names key (key (s.reg 5)) t []
  have ext (i) (ni : i∉names t) (live : i∈s.heap.keys) :
      i∉names raw ∧ u.heap.lookup i=s.heap.lookup i := by
    have inM : i∈m.heap.keys := by
      apply Finmap.mem_keys.mpr
      obtain ⟨row,look⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
      exact Finmap.mem_of_lookup_eq_some ((search.frame i ni).trans look)
    have miss : i≠p.addr := by intro eq;rw [eq] at inM;exact fresh_free m.heap inM
    have sepNames : i∉stackNames z.2 ∪ names z.1 := initialNames ▸ ni
    have split := Finset.notMem_union.mp sepNames
    have notPlaced : i∉names (placed p z.1) := fun hi => (Finset.mem_insert.mp (placed_names z.1 p hi)).elim miss split.2
    have notUnion : i∉stackNames z.2∪names (placed p z.1) := Finset.notMem_union.mpr ⟨split.1,notPlaced⟩
    have notRaw : i∉names raw := recover_names z.2 (placed p z.1) ▸ notUnion
    exact ⟨notRaw,(endFrame i notRaw).trans ((returned _ notUnion).trans
      ((publish.frame _ split.2 inM).trans (search.frame i ni)))⟩
  have finalNames : names (finalTree t.isRed raw)=names raw := by
    cases t.isRed with | black => rfl | red => exact (paint_rewrite black raw).keys
  refine ⟨u,p,pdata,?_,done_ ▸ root',⟨done_ ▸ idx,done_ ▸ sep',?_,references_changed index.references p (pdata ▸ new_) key,?_⟩,
    fun i ni live => (ext i ni live).2,fun i ni live => by rw [done_,finalNames];exact (ext i ni live).1⟩
  · have boot := (beginInsert.sound 0 (begin_exec s t index.stored ptr)).1
    have last := (finishRoot.sound 0 ev).1
    have whole := Routine.seq_runs 0 boot (Routine.seq_runs 0 down (Routine.seq_runs 0 put_ (Routine.seq_runs 0 up last)))
    apply whole.mono
    · have pathCost := Nat.mul_le_mul_left (returnBody.cost+2) stackBound
      dsimp only [insertionRate]
      rw [Nat.mul_succ (beginInsert.cost+P.body.cost+returnBody.cost+(mark 4).cost+finishRoot.cost+24)]
      rw [Nat.mul_succ (P.body.cost+2)]
      nlinarith [Nat.zero_le (((mark 4).cost+beginInsert.cost+finishRoot.cost+20)*t.depth)]
    · change max s.size (max s.size (max (m.size+1) (max b.size w.size))) ≤ s.size+1
      omega
  · intro i hi
    obtain ⟨r,lk,first⟩ := index.table i hi
    exact ⟨r,(ext _ (fun old => Finset.disjoint_left.mp index.disjoint hi old) (Finmap.mem_of_lookup_eq_some lk)).2.trans lk,first⟩
  · apply Finset.disjoint_left.mpr
    intro i hi
    rw [done_,finalNames]
    obtain ⟨_,rd,_⟩ := index.table i hi
    exact (ext _ (fun old => Finset.disjoint_left.mp index.disjoint hi old) (Finmap.mem_of_lookup_eq_some rd)).1


end Probe

def insertion : Routine 16 4 := .seq 0 (beginInsert.code 0) (.seq 0 descent
  (.seq 0 putSlot (.seq 0 unwind (finishRoot.code 0))))

def insertionRate := beginInsert.cost+descentBody.cost+returnBody.cost+(mark 4).cost+finishRoot.cost+24

structure Index (key : Word → ℝ) (ids : Finset ℕ) (h : Heap 4) (t : Tree) : Prop where
  stored : Stored h t
  separate : Separate t
  table : Table h ids key
  references : References ids t
  disjoint : Disjoint ids (names t)

/-- Register zero supplies the root, five the new payload handle, and six
its scalar key. The output is ready for another operation on the same table. -/
theorem insertion_runs {key : Word → ℝ} {ids t} (s : Mem) (index : Index key ids s.heap t)
    (ptr : s.reg 0=root t) (new_ : ∃ i ∈ ids,s.reg 5=.ptr i) (input : s.reg 6=.scalar (key (s.reg 5))) :
    ∃ u p, p.data=s.reg 5 ∧ insertion.Runs s u (insertionRate*(t.depth+1)) (s.size+1) ∧
      u.reg 0=root (changed t p key) ∧ Index key ids u.heap (changed t p key) ∧
      (∀ i ∉ names t, i ∈ s.heap.keys → u.heap.lookup i=s.heap.lookup i) ∧
      (∀ i ∉ names t, i ∈ s.heap.keys → i∉names (changed t p key)) := by
  obtain ⟨u,p,data,run,out,ok,frame,free⟩ := scalarProbe.insertion_runs s
    (key:=key) (ids:=ids) (t:=t)
    ⟨index.stored,index.separate,index.table,index.references,index.disjoint⟩ ptr new_ input
  exact ⟨u,p,data,run,out,⟨ok.stored,ok.separate,ok.table,ok.references,ok.disjoint⟩,frame,free⟩

end DCH.Columns.TreeMachine
