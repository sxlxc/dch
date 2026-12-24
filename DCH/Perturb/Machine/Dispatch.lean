module

public import DCH.Perturb.Machine.Workspace
import Mathlib.Tactic

/-! A finite layout dispatcher. The selector reads six ordinary tag fields
through bounded pointer paths and compares them directly with the fixed
constructor tags of each candidate layout. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template.Dispatch
open PointerMachine
open Merger.Physical.BridgeCode (Atom Script)
open scoped Classical

abbrev Mode := Fin 6 → Fin 4

def same (paths : Fin 6→Binding A F) (src : Fin A→Fin R) (x y : Fin R) (m : Mode) : List (Fin 6) → Script R F
  | [] => .atom (.assignment (.constant 1 x))
  | i::is => .seq ((paths i).load src x) (.seq (.atom (.assignment (.constant (m i).val y)))
      (.branch (.equal x y) (same paths src x y m is) (.atom (.assignment (.constant 0 x)))))

def Keep (x y : Fin R) (s t : Store R F) := t.heap=s.heap ∧ ∀j,j≠x → j≠y → t.reg j=s.reg j
theorem kept_put (s : Store R F) (x y : Fin R) (w : Word) : Keep x y s (s.put x w) :=
  ⟨rfl,fun _ ne _ => Function.update_of_ne ne ..⟩
theorem Keep.trans {s t u : Store R F} (h : Keep x y s t) (g : Keep x y t u) : Keep x y s u :=
  ⟨g.1.trans h.1,fun j l r => (g.2 j l r).trans (h.2 j l r)⟩

theorem same_exec (paths : Fin 6→Binding A F) (src : Fin A→Fin R) (x y : Fin R) (apart : x≠y)
    (other : ∀ a,src a≠x ∧ src a≠y) (m cur : Mode) (is : List (Fin 6)) (s : Store R F)
    (ok : ∀ i,(paths i).value (s.reg ∘ src) s.heap=some (.scalar (cur i).val)) :
    ∃ t,(same paths src x y m is).exec s=some t ∧ Keep x y s t ∧
      t.reg x=.scalar (if ∀i∈is,cur i=m i then 1 else 0) := by
  induction is generalizing s with
  | nil => exact ⟨_,rfl,kept_put ..,by simp [Store.put]⟩
  | cons i is ih =>
    let u := (s.put x (.scalar (cur i).val)).put y (.scalar (m i).val)
    have pair : Keep x y s u := ⟨rfl,fun j l r => (Function.update_of_ne r ..).trans (Function.update_of_ne l ..)⟩
    have ux : u.reg x=.scalar (cur i).val := by simp [u,Store.put,Function.update_of_ne apart]
    have uy : u.reg y=.scalar (m i).val := by simp [u,Store.put]
    have ls := (paths i).load_ok src x s _ (ok i)
    have start : (Script.seq ((paths i).load src x) (.atom (.assignment (.constant (m i).val y)))).exec s=some u := by
      simp [Script.exec,ls,Atom.exec,Assignment.eval,u]
    by_cases eq : cur i=m i
    · obtain ⟨t,run,keep,ans⟩ := ih u (fun j => by
        have regs : u.reg ∘ src=s.reg ∘ src := funext fun a => pair.2 _ (other a).1 (other a).2
        rw [regs,pair.1];exact ok j)
      have test : (Comparison.equal x y).target u=some true := by simp [Comparison.target,ux,uy,eq]
      refine ⟨t,?_,pair.trans keep,by simpa [eq] using ans⟩
      simpa only [same,Script.exec,ls,Option.bind_some,Atom.exec,Assignment.eval,show (s.put x (.scalar (cur i).val)).put y (.scalar (m i).val)=u from rfl,test,↓reduceIte] using run
    · have test : (Comparison.equal x y).target u=some false := by simp [Comparison.target,ux,uy,Fin.val_ne_of_ne eq]
      refine ⟨u.put x (.scalar 0),?_,pair.trans (kept_put ..),by simp [Store.put,eq]⟩
      simp only [same,Script.exec,ls,Option.bind_some,Atom.exec,Assignment.eval,show (s.put x (.scalar (cur i).val)).put y (.scalar (m i).val)=u from rfl,test,Bool.false_eq_true,↓reduceIte]

def search (paths : Fin 6→Binding A F) (src : Fin A→Fin R) (x y : Fin R) (routines : Mode→Routine R F) : List Mode → Routine R F
  | [] => Routine.skip _ _
  | m::rest => Routine.seq x ((same paths src x y m (List.finRange 6)).code x)
      (Routine.seq x ((Assignment.constant 1 y).routine F) (Routine.branch (.equal x y) (routines m) (search paths src x y routines rest)))

def overhead (paths : Fin 6→Binding A F) (src : Fin A→Fin R) (x y : Fin R) : List Mode→ℕ
  | [] => 0
  | m::rest => (same paths src x y m (List.finRange 6)).cost+4+overhead paths src x y rest

theorem selects (paths : Fin 6→Binding A F) (src : Fin A→Fin R) (x y : Fin R) (apart : x≠y)
    (other : ∀ a,src a≠x ∧ src a≠y) (routines : Mode→Routine R F) (ms : List Mode) (cur : Mode)
    (s : Store R F) (inList : cur∈ms) (ok : ∀ i,(paths i).value (s.reg ∘ src) s.heap=some (.scalar (cur i).val))
    (post : Store R F→Prop) (K : ℕ) (body : ∀ u,Keep x y s u → ∃ v,(routines cur).Runs u v K u.size ∧ post v) :
    ∃ t,(search paths src x y routines ms).Runs s t (overhead paths src x y ms+K) s.size ∧ post t := by
  induction ms generalizing s with
  | nil => simp at inList
  | cons m rest ih =>
    obtain ⟨u,walk,keep,ans⟩ := same_exec paths src x y apart other m cur (List.finRange _) s ok
    let v := u.put y (.scalar 1)
    have ku : Keep x y u v := ⟨rfl,fun _ _ ne => Function.update_of_ne ne ..⟩
    have kv := keep.trans ku
    have ux : v.reg x=u.reg x := Function.update_of_ne apart ..
    have uy : v.reg y=.scalar 1 := by simp [v,Store.put]
    have cond : (∀i∈List.finRange 6,cur i=m i) ↔ cur=m := by simp [funext_iff]
    rw [if_congr cond rfl rfl] at ans
    have run := ((same paths src x y m (List.finRange 6)).sound x walk).1
    have cp : (Assignment.constant 1 y).eval u=some v := rfl
    have us : u.size=s.size := by simp [Store.size,keep.1]
    have vs : v.size=s.size := by simp [Store.size,kv.1]
    by_cases eq : cur=m
    · subst m
      obtain ⟨t,call,last⟩ := body v kv
      have yes_ : (Comparison.equal x y).target v=some true := by simp [Comparison.target,ux,uy,ans]
      have result := Routine.seq_runs x run (Routine.seq_runs x (Assignment.runs cp) (Physical.yes (Q:=search paths src x y routines rest) yes_ call))
      exact ⟨t,result.mono (by simp only [overhead];omega) (by simp [us,vs]),last⟩
    · have next (i) : (paths i).value (v.reg ∘ src) v.heap=some (.scalar (cur i).val) := by
        rw [show v.reg ∘ src=s.reg ∘ src from funext fun a => kv.2 _ (other a).1 (other a).2,kv.1];exact ok i
      obtain ⟨t,call,last⟩ := ih v ((List.mem_cons.mp inList).resolve_left eq) next (fun w kw => body w (kv.trans kw))
      have no_ : (Comparison.equal x y).target v=some false := by simp [Comparison.target,ux,uy,ans,eq]
      have result := Routine.seq_runs x run (Routine.seq_runs x (Assignment.runs cp) (Physical.no (P:=routines m) no_ call))
      exact ⟨t,result.mono (by simp only [overhead];omega) (by simp [us,vs]),last⟩

end DCH.Perturb.Sparse.Physical.Template.Dispatch
