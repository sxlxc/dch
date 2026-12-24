module

public import DCH.Columns.TreeReturn
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! In-place slot search for a bounded-record key comparator. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def References (ids : Finset ℕ) (t : Tree) :=
  t.All (fun v => ∃ a ∈ ids, v.data=.ptr a)

variable {β : Type} [LinearOrder β]

def locate (key : Word → β) (k : β) : Tree → List Crumb → Tree × List Crumb
  | .nil,fs => (.nil,fs)
  | t@(.node c l v r),fs =>
    if k=key v.data then (t,fs)
    else if k<key v.data then locate key k l (⟨false,c,v,r⟩::fs)
    else locate key k r (⟨true,c,v,l⟩::fs)

theorem locate_names (key : Word → β) (k : β) (t : Tree) (fs : List Crumb) :
    let z := locate key k t fs
    stackNames z.2∪names z.1=stackNames fs∪names t := by
  induction t generalizing fs with
  | nil => rfl
  | node c l v r il ir =>
    simp only [locate]
    split
    · rfl
    split
    · rw [il];ext i;simp [stackNames,Crumb.names,names];tauto
    · rw [ir];ext i;simp [stackNames,Crumb.names,names];tauto

theorem locate_depth (key : Word → β) (k : β) (t : Tree) (fs : List Crumb) :
    (locate key k t fs).2.length ≤ fs.length+t.depth := by
  induction t generalizing fs with
  | nil => simp [locate,depth]
  | node c l v r il ir =>
    simp only [locate,depth]
    split
    · exact Nat.le_add_right ..
    split
    · specialize il (⟨false,c,v,r⟩::fs);rw [List.length_cons] at il;omega
    · specialize ir (⟨true,c,v,l⟩::fs);rw [List.length_cons] at ir;omega

def descentTest : Comparison 16 := .equal 12 15
def Saved (s u : Mem) := ∀ j : Fin 16, 5≤j.val → j≠9 → j≠12 → u.reg j=s.reg j

structure SearchPost (s u : Mem) (initial : Tree) (result : Tree × List Crumb) : Prop where
  root : u.reg 0=TreeMachine.root result.1
  frames : Stack u.heap (u.reg 4) result.2
  tree : Stored u.heap result.1
  separate : Separate result.1
  apart : Disjoint (names result.1) (stackNames result.2)
  saved : Saved s u
  frame : ∀ i ∉ names initial,u.heap.lookup i=s.heap.lookup i
  size : u.size=s.size


/-- A comparison reads immutable payload fields. Two argument registers
are available so the same descent and balancing code supports both scalar
and lexicographic keys. -/
structure Probe (β : Type) [LinearOrder β] where
  field : (Fin 4 → Word) → β → Prop
  arg : Word → Word → β → Prop
  body : Code
  missing : ∀ (s : Mem), s.reg 0=.nil → s.reg 15=.nil → body.exec s=some (s.put 12 (.scalar 1))
  hit : ∀ {s : Mem} {c l} {v : Entry} {r a rec} {k : β}, s.reg 0=.ptr v.addr →
    s.heap.lookup v.addr=some (orientedRow false c l v r) → v.data=.ptr a →
    s.heap.lookup a=some rec → field rec k → arg (s.reg 6) (s.reg 13) k → s.reg 15=.nil →
    ∃ u,body.exec s=some u ∧ u.reg 0=s.reg 0 ∧ u.reg 4=s.reg 4 ∧ u.heap=s.heap ∧
      u.reg 12=.scalar 1 ∧ Saved s u
  follow : ∀ (s : Mem) (f : Crumb) (t : Tree) (a : ℕ) (rec : Fin 4 → Word) (k x : β),
    s.reg 0=.ptr f.parent.addr → s.heap.lookup f.parent.addr=some (orientedRow f.dir f.color t f.parent f.sibling) →
    f.parent.data=.ptr a → s.heap.lookup a=some rec → field rec x → arg (s.reg 6) (s.reg 13) k →
    s.reg 15=.nil → k≠x → f.dir=decide (¬k<x) →
    ∃ u, body.exec s=some u ∧ u.reg 0=root t ∧ u.reg 4=.ptr f.parent.addr ∧
      u.heap=s.heap.insert f.parent.addr (f.record (s.reg 4)) ∧
      (∀ j : Fin 16, 5≤j.val → j≠9 → u.reg j=s.reg j)

namespace Probe
variable (P : Probe β)
def Table (h : Heap 4) (ids : Finset ℕ) (key : Word → β) :=
  ∀ a ∈ ids, ∃ words, h.lookup a=some words ∧ P.field words (key (.ptr a))

def descent : Routine 16 4 := .repeatWhile descentTest 0 (P.body.code 0)

private theorem search_stop {s z : Mem} {t fs} (ev : P.body.exec s=some z)
    (flag : s.reg 12=.nil) (null : s.reg 15=.nil)
    (stop : z.reg 12=.scalar 1) (zero : z.reg 15=.nil) (post : SearchPost s z t (t,fs)) :
    ∃ u, P.descent.Runs s u ((P.body.cost+2)*(t.depth+1)+1) s.size ∧ SearchPost s u t (t,fs) := by
  have start : descentTest.target s=some true := by simp [descentTest,Comparison.target,flag,null]
  have end_ : descentTest.target z=some false := by simp [descentTest,Comparison.target,stop,zero]
  have go := Routine.while_step start (P.body.sound 0 ev).1 (Routine.while_done (reg:=0) (body:=P.body.code 0) end_)
  refine ⟨z,go.mono ?_ (by simp [post.size]),post⟩
  have := Nat.mul_le_mul_left (P.body.cost+2) (show 1≤t.depth+1 by omega)
  omega

theorem descent_runs (s : Mem) (t : Tree) (fs : List Crumb) (k : β) (key : Word → β) (ids : Finset ℕ)
    (tab : P.Table s.heap ids key) (refs : References ids t) (apartKeys : Disjoint ids (names t))
    (old : Stored s.heap t) (sep : Separate t) (outside : Disjoint (names t) (stackNames fs))
    (stack : Stack s.heap (s.reg 4) fs) (ptr : s.reg 0=root t) (arg : P.arg (s.reg 6) (s.reg 13) k)
    (flag : s.reg 12=.nil) (null : s.reg 15=.nil) :
    ∃ u, P.descent.Runs s u ((P.body.cost+2)*(t.depth+1)+1) s.size ∧
      SearchPost s u t (locate key k t fs) := by
  induction t generalizing s fs with
  | nil =>
    apply P.search_stop (P.missing s ptr null) flag null rfl null
    exact ⟨ptr,stack,old,sep,outside,fun j _ _ n => Function.update_of_ne n ..,fun _ _ => rfl,rfl⟩
  | node c l v r il ir =>
    obtain ⟨atV,subL,subR⟩ := stored_node (dir:=false) |>.mp old
    obtain ⟨⟨a,mem,data⟩,refL,refR⟩ := refs
    obtain ⟨rec,words,first⟩ := tab a mem
    rw [←data] at first
    by_cases eq : k=key v.data
    · rw [locate,ite_eq_left eq]
      obtain ⟨z,ev,rt,hd,heap,stop,saved⟩ := P.hit (v:=v) (c:=c) (l:=l) (r:=r) ptr atV data words first (eq ▸ arg) null
      apply P.search_stop ev flag null stop ((saved 15 (by decide) (by decide) (by decide)).trans null)
      refine ⟨rt.trans ptr,?_,?_,sep,outside,saved,by rw [heap];simp,congrArg (fun h => h.keys.card) heap⟩
      · rw [heap,hd];exact stack
      · rw [heap];exact old
    · have branch (dir : Bool) (t b : Tree) (f : Crumb) (fdef : f=⟨dir,c,v,b⟩)
          (same : node dir c t v b=.node c l v r) (chosen : dir=decide (¬k<key v.data))
          (small : References ids t)
          (ih : ∀ (s : Mem) fs, P.Table s.heap ids key → Stored s.heap t → Separate t →
            Disjoint (names t) (stackNames fs) → Stack s.heap (s.reg 4) fs → s.reg 0=root t →
            P.arg (s.reg 6) (s.reg 13) k → s.reg 12=.nil → s.reg 15=.nil →
            ∃ u, P.descent.Runs s u ((P.body.cost+2)*(t.depth+1)+1) s.size ∧ SearchPost s u t (locate key k t fs))
          (depth_ : t.depth+1≤(RBNode.node c l v r).depth) :
          ∃ u, P.descent.Runs s u ((P.body.cost+2)*((RBNode.node c l v r).depth+1)+1) s.size ∧
            SearchPost s u (.node c l v r) (locate key k t (f::fs)) := by
        subst f
        let f : Crumb := ⟨dir,c,v,b⟩
        obtain ⟨rd,child,sib⟩ := stored_node.mp (same ▸ old)
        obtain ⟨va,vb,db,st,sb⟩ := separate_node.mp (same ▸ sep)
        obtain ⟨z,ev,rt,head,heap,keep⟩ := P.follow s f t a rec k (key v.data) ptr rd data words first arg null eq chosen
        have frame (i) (ne : i≠v.addr) : z.heap.lookup i=s.heap.lookup i := heap ▸ Finmap.lookup_insert_of_ne _ ne
        have split : Disjoint f.names (stackNames fs) ∧ Disjoint (names t) (stackNames fs) :=
          (f.names_join t ▸ (show Disjoint (names (f.join t)) (stackNames fs) by change Disjoint (names (node dir c t v b)) _;rwa [same])) |> Finset.disjoint_union_left.mp
        have disV : v.addr ∉ stackNames fs := fun h => Finset.disjoint_left.mp split.1 (by simp [f,Crumb.names]) h
        have tab' : P.Table z.heap ids key := fun i hi => by
          obtain ⟨row,lk,val⟩ := tab i hi
          have ne : i≠v.addr := by intro e;subst i;exact Finset.disjoint_left.mp apartKeys hi (by simp [names])
          exact ⟨row,(frame i ne).trans lk,val⟩
        have isStack : Stack z.heap (z.reg 4) (f::fs) := head ▸ Stack.cons (heap ▸ Finmap.lookup_insert _)
          (sib.mono (fun i hi => frame i (fun e => vb (e ▸ hi)))) sb vb split.1
          (stack.mono (fun i hi => frame _ (fun e => disV (e ▸ hi))))
        have distinct : Disjoint (names t) (stackNames (f::fs)) := by
          rw [stackNames,Finset.disjoint_union_right]
          exact ⟨Finset.disjoint_left.mpr (fun i hit hi => (Finset.mem_insert.mp hi).elim
            (fun id => va (id ▸ hit)) (Finset.disjoint_left.mp db hit)),split.2⟩
        obtain ⟨u,run,post⟩ := ih z _ tab' (child.mono (fun i hi => frame i (fun e => va (e ▸ hi)))) st
          distinct isStack rt (by rw [keep 6 (by decide) (by decide), keep 13 (by decide) (by decide)]; exact arg)
          ((keep 12 (by decide) (by decide)).trans flag) ((keep 15 (by decide) (by decide)).trans null)
        have go : descentTest.target s=some true := by simp [descentTest,Comparison.target,flag,null]
        obtain ⟨step_,size⟩ := P.body.sound 0 ev
        have walk := Routine.while_step go step_ run
        have count := Nat.mul_le_mul_left (P.body.cost+2) depth_
        refine ⟨u,walk.mono (by rw [Nat.mul_succ (P.body.cost+2) (RBNode.node c l v r).depth];omega)
          (by simp [size]),⟨post.root,post.frames,post.tree,post.separate,post.apart,?_,?_,post.size.trans size⟩⟩
        · intro j hj n9 n12;exact (post.saved _ hj n9 n12).trans (keep _ hj n9)
        · intro i hi
          rw [←same,names_node] at hi
          simp only [Finset.mem_insert,Finset.mem_union,not_or] at hi
          exact (post.frame _ hi.2.1).trans (frame _ hi.1)
      rw [locate,ite_eq_right eq]
      by_cases lt : k<key v.data
      · rw [ite_eq_left lt]
        apply branch false l r _ rfl rfl (by simp [lt]) refL
        · exact fun s fs tab => il s fs tab refL (apartKeys.mono_right (by intro i hi;simp [names,hi]))
        · simp [depth]
      · rw [ite_eq_right lt]
        apply branch true r l _ rfl rfl (by simp [lt]) refR
        · exact fun s fs tab => ir s fs tab refR (apartKeys.mono_right (by intro i hi;simp [names,hi]))
        · simp [depth]

end Probe
end DCH.Columns.TreeMachine
