module

public import DCH.JoinDelete.ExtractorInstall
import Mathlib.Tactic

/-! Thread the entire replacement leaf by walking the permanent hull and
the transferred output in parallel. Each obsolete lower occurrence is
released on its own iteration. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorInstall
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

def BeforeList (h : Storage) : List Binding→Prop
  | [] => True
  | e::xs => Before h e (headOf Binding.parent xs) (headOf Binding.leaf xs) ∧ BeforeList h xs

def AfterList (h : Storage) (owner : ℕ) (prev : Word) : List Binding→Prop
  | [] => True
  | e::xs => Installed h e owner prev ∧ AfterList h owner (.ptr e.leaf) xs

def last (prev : Word) : List Binding→Word
  | [] => prev
  | e::xs => last (.ptr e.leaf) xs

def retired (xs : List Binding) := (xs.flatMap (fun e => e.old.toList)).toFinset

theorem Before.copy {h k e a b} (old : Before h e a b) (keep : ∀ i∈e.rows,k.lookup i=h.lookup i) : Before k e a b := by
  have field (i) (hi : i∈e.rows) (f) : FingerTree.Code.read k i f=FingerTree.Code.read h i f := by simp [FingerTree.Code.read,keep i hi]
  have alive (i) (hi : i∈e.rows) (mem : i∈h.keys) : i∈k.keys := by
    apply Finmap.mem_keys.mpr;rw [←Finmap.lookup_isSome,keep i hi];exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem)
  exact ⟨(field _ (by simp [Binding.rows]) _).trans old.parentNext,(field _ (by simp [Binding.rows]) _).trans old.leafNext,
    (field _ (by simp [Binding.rows]) _).trans old.base,(field _ (by simp [Binding.rows]) _).trans old.locator,
    (field _ (by simp [Binding.rows]) _).trans old.old,alive _ (by simp [Binding.rows]) old.baseLive,
    fun i hi => alive i (by cases found : e.old <;> simp_all [Binding.rows,Option.mem_def]) (old.oldLive i hi)⟩

theorem BeforeList.copy {h k xs} (old : BeforeList h xs) (keep : ∀ i∈xs.flatMap Binding.rows,k.lookup i=h.lookup i) : BeforeList k xs := by
  induction xs with
  | nil => trivial
  | cons e xs ih =>
    exact ⟨old.1.copy (fun i hi => keep i (List.mem_append_left _ hi)),ih old.2 (fun i hi => keep i (List.mem_append_right _ hi))⟩

theorem Installed.copy {h k e owner prev} (old : Installed h e owner prev) (keep : ∀ i∈e.rows,k.lookup i=h.lookup i) : Installed k e owner prev := by
  have field (i) (hi : i∈e.rows) (f) : FingerTree.Code.read k i f=FingerTree.Code.read h i f := by simp [FingerTree.Code.read,keep i hi]
  rcases old with ⟨a,b,c,d,l,s,x,y⟩
  constructor <;> first | exact (field _ (by simp [Binding.rows]) _).trans a | exact (field _ (by simp [Binding.rows]) _).trans b |
    exact (field _ (by simp [Binding.rows]) _).trans c | exact (field _ (by simp [Binding.rows]) _).trans d |
    exact (field _ (by simp [Binding.rows]) _).trans l | exact (field _ (by simp [Binding.rows]) _).trans s |
    exact (field _ (by simp [Binding.rows]) _).trans x | exact (field _ (by simp [Binding.rows]) _).trans y

def guard : Code := .branch (.equal 0 1) (assign (.clear 14)) (assign (.copy 11 14))
def loop : Routine 16 9 := .repeatWhile (.equal 14 11) 0 (.seq 0 one (guard.code 0))

private theorem guard_exec (m : Mem) (xs : List Binding) (owner : ℕ) (p : m.reg 0=headOf Binding.leaf xs)
    (zero : m.reg 1=.nil) (own : m.reg 11=.ptr owner) :
    guard.exec m=some (m.put 14 (if xs.isEmpty then .nil else .ptr owner)) := by
  cases xs <;> simp [guard,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,p,zero,headOf,ptr,own]

theorem loop_runs (m : Mem) (xs : List Binding) (owner : ℕ) (prev : Word) (ready : BeforeList m.heap xs)
    (separate : (xs.flatMap Binding.rows).Nodup) (out : m.reg 0=headOf Binding.leaf xs) (outer : m.reg 15=headOf Binding.parent xs)
    (zero : m.reg 1=.nil) (prior : m.reg 3=prev) (own : m.reg 11=.ptr owner) (flag_ : m.reg 14=if xs.isEmpty then .nil else .ptr owner) :
    ∃ n,loop.Runs m n (40*xs.length+1) m.size ∧ AfterList n.heap owner prev xs ∧
      n.reg 3=last prev xs ∧ n.reg 11=.ptr owner ∧ n.reg 12=m.reg 12 ∧ n.reg 13=m.reg 13 ∧
      (∀ i∉xs.flatMap Binding.rows,n.heap.lookup i=m.heap.lookup i) ∧ n.heap.keys=m.heap.keys\retired xs ∧
      (∀ i∈xs.map Binding.parent,∀ f,f≠3 → f≠5 → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      ∀ i f,f=0 ∨ f=1 → i∉retired xs → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := by
  induction xs generalizing m prev with
  | nil =>
    have halt : (Comparison.equal 14 11).target m=some false := by simp [Comparison.target,flag_,own]
    exact ⟨m,by simpa [loop] using Routine.while_done (reg:=0) (body:=.seq 0 one (guard.code 0)) halt,trivial,prior,own,rfl,rfl,
      fun _ _ => rfl,by simp [retired],by simp,fun _ _ _ _ => rfl⟩
  | cons e xs ih =>
    obtain ⟨sep,nd,apart⟩ := List.nodup_append.mp separate
    have go : (Comparison.equal 14 11).target m=some true := by simp [Comparison.target,flag_,own]
    obtain ⟨u,changed,installed,leaf',parent',prev',zero',own',r12,r13,frame,keys,parentFields,coords⟩ :=
      one_runs m e owner prev _ _ ready.1 sep out outer zero prior own
    let w := u.put 14 (if xs.isEmpty then .nil else .ptr owner)
    have test := guard_exec u xs owner leaf' zero' own'
    have body := Routine.seq_runs 0 changed (guard.sound 0 test).1
    have rest : BeforeList w.heap xs := ready.2.copy (fun i hi => frame i (fun no => apart _ no _ hi rfl))
    obtain ⟨n,walk,post,last_,atOwner,where12,where13,others,live,oldParent,fields⟩ :=
      ih w (.ptr e.leaf) rest nd leaf' parent' zero' prev' own' (by simp [w,Store.put])
    have us := changed.output_size
    have trace := Routine.while_step go body walk
    refine ⟨n,trace.mono ?_ ?_,⟨installed.copy (fun i hi => others i (fun no => apart _ hi _ no rfl)),post⟩,
      last_,atOwner,where12.trans r12,where13.trans r13,?_,?_,?parents,?_⟩
    case parents =>
      intro i mem f h3 h5
      rcases List.mem_cons.mp mem with rfl|rest
      · have out : e.parent∉xs.flatMap Binding.rows := fun hit => apart _ (by simp [Binding.rows]) _ hit rfl
        exact (show FingerTree.Code.read n.heap e.parent f=FingerTree.Code.read w.heap e.parent f by simp [FingerTree.Code.read,others _ out]).trans (parentFields f h3 h5)
      · obtain ⟨q,hq,addr⟩ := List.mem_map.mp rest
        have seen : i∈xs.flatMap Binding.rows := addr ▸ List.mem_flatMap.mpr ⟨q,hq,by simp [Binding.rows]⟩
        have out : i∉e.rows := fun hit => apart _ hit _ seen rfl
        exact (oldParent i rest f h3 h5).trans (by simp [w,Store.put,FingerTree.Code.read,frame _ out])
    · change 35+1+2+2+(40*xs.length+1)≤_;simp;omega
    · change max (max m.size (max m.size u.size)) (max u.size u.size)≤m.size;omega
    · intro i hi
      simp only [List.flatMap_cons,List.mem_append,not_or] at hi
      exact (others i hi.2).trans (frame i hi.1)
    · change n.heap.keys=w.heap.keys\retired xs at live
      rw [live,show w.heap.keys=u.heap.keys from rfl,keys]
      ext i;simp [retired];tauto
    · intro i f coord safe
      simp only [retired,List.flatMap_cons,List.toFinset_append,Finset.mem_union,List.mem_toFinset,not_or] at safe
      exact (fields i f coord (by simpa [retired] using safe.2)).trans (coords i f coord safe.1)

end DCH.JoinDelete.Physical.ExtractorInstall
