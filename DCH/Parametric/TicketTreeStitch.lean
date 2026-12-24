module

public import DCH.Parametric.TicketTreeSpine
import Mathlib.Tactic

/-! A first read of the new head determines which of the two possible
records must change. The hit path restores the previous release pointer. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open Arena (front)
variable {h frame : ArenaRows} {xs ys : List ℕ}

theorem stitch_runs (s : Wide) (heap : s.heap=h ∪ frame)
    (old : Spine h xs) (fresh : Spine h ys) (short : ys.length≤2)
    (diff : List.Disjoint ys xs) (unique : ys.Nodup)
    (next : s.reg 19=front ys .nil) (last : s.reg 23=front xs .nil) :
    ∃ t k,(stitch.code 0).Runs s t 7 s.size ∧ t.heap=k ∪ frame ∧ Joined h k ys xs s t := by
  cases ys with
  | nil =>
    let t := (s.put 22 .nil).put 19 (s.reg 23)
    have ev : stitch.exec s=some t := by
      simp [stitch,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,t,Store.put,next,front]
    refine ⟨t,h,(stitch.sound 0 ev).1.mono (by decide) le_rfl,heap,rfl,fun _ _ => rfl,old,?_,?_⟩
    · simpa [t,Store.put] using last
    · intro i hi;simp [t,Store.put,Function.update_of_ne (show i≠19 by omega),Function.update_of_ne (show i≠22 by omega)]
  | cons a ys =>
    obtain ⟨⟨r,rd,link⟩,tail⟩ := fresh
    have hit : s.heap.lookup a=some r := by
      rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
    have old_ : a∉xs := fun ha => diff (.head _) ha
    cases ys with
    | nil =>
      let k := tailLink h a r xs
      let t : Wide := ⟨((s.put 22 .nil).put 20 .nil).reg,k ∪ frame⟩
      have write : s.heap.insert a (Function.update r 5 (s.reg 23))=k ∪ frame := by
        rw [heap,Finmap.insert_union,last];rfl
      have ev : stitch.exec s=some t := by
        simp [stitch,assign,load,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
          t,Store.put,next,front,hit,link,write]
      refine ⟨t,k,(stitch.sound 0 ev).1.mono (by decide) le_rfl,rfl,tail_data rd _,?_,
        tail_spine old old_ r,?_,?_⟩
      · exact fun i miss => Finmap.lookup_insert_of_ne _ (mt List.mem_singleton.mpr miss)
      · exact next
      · intro i hi;simp [t,Store.put,Function.update_of_ne (show i≠20 by omega),Function.update_of_ne (show i≠22 by omega)]
    | cons b ys =>
      have empty : ys=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at short;omega)
      subst ys
      obtain ⟨⟨v,read,_⟩,_⟩ := tail
      have hit' : s.heap.lookup b=some v := by
        rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read),read]
      have no : b∉xs := fun hb => diff (.tail _ (.head _)) hb
      have ne : a≠b := by simpa using unique
      let k := tailLink h b v xs
      let t : Wide := ⟨((s.put 22 .nil).put 20 (.ptr b)).reg,k ∪ frame⟩
      have write : s.heap.insert b (Function.update v 5 (s.reg 23))=k ∪ frame := by
        rw [heap,Finmap.insert_union,last];rfl
      have ev : stitch.exec s=some t := by
        simp [stitch,assign,load,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
          t,Store.put,next,front,hit,hit',link,write]
      refine ⟨t,k,(stitch.sound 0 ev).1.mono (by decide) le_rfl,rfl,tail_data read _,?_,
        ⟨⟨r,(Finmap.lookup_insert_of_ne _ ne).trans rd,link⟩,tail_spine old no v⟩,?_,?_⟩
      · exact fun i miss => Finmap.lookup_insert_of_ne _ (fun eq => miss (by simp [eq]))
      · exact next
      · intro i hi;simp [t,Store.put,Function.update_of_ne (show i≠20 by omega),Function.update_of_ne (show i≠22 by omega)]

end DCH.Parametric.Outer.Catalog.TicketTree
