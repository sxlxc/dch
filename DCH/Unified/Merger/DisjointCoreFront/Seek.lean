module
public import DCH.Unified.Merger.DisjointCoreFront.Cursor
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.Guard
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open InitLane (Wide)
open FingerTree24Mut (Step)
open scoped Classical

variable {x : Data} {r k : ℕ} {h f : Heap} {v : Loc} {d back : Bool}
  {z : SiteData} {s t a : Wide}

structure Keep (s t : Wide) : Prop where
  heap : t.heap = s.heap
  reg : ∀ i : Fin 35, i ≠ 0 → i ≠ 5 → i ≠ 15 → t.reg i = s.reg i

theorem Keep.trans (ab : Keep s a) (bc : Keep a t) : Keep s t :=
  ⟨bc.heap.trans ab.heap,fun i j p q => (bc.reg i j p q).trans (ab.reg i j p q)⟩

theorem Keep.zero (s : Wide) (w : Word) : Keep s (s.put 0 w) :=
  ⟨rfl,fun _ ne _ _ => Function.update_of_ne ne ..⟩

def test (d : Bool) : Step 35 10 := .seq (.read 0 5 5)
  (.ifEq 5 8 (.clear 15) (.read 5 (endpoint d) 15))

def seek (d back : Bool) : ℕ → Step 35 10
  | 0 => .clear 0
  | n+1 => .ifEq 0 8 .skip (.seq (test d) (.ifEq 15 22 .skip
    (.seq (.read 0 (link back) 0) (seek d back n))))

theorem test_exec (g : Graph x r h) (part : Split s.heap h f) (m : z ∈ x.both)
    (cur : s.reg 0 = .ptr z.addr) (zero : s.reg 8 = .nil) (pivot : s.reg 22 = .ptr v.node)
    (d : Bool) :
    ∃ t p q, (test d).exec s = some t ∧ Keep s t ∧ t.reg 0 = s.reg 0 ∧
      h.lookup z.addr = some (siteRow z p q) ∧ (t.reg 15 = t.reg 22 ↔ found x v d (s.reg 0)) := by
  obtain ⟨b,n⟩ : ∃ b, z ∈ x.archive b := by
    rcases List.mem_append.mp m with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp n
  have lk := ((g.resident b).rows i hi).1
  rw [eq] at lk
  let w := optPtr (z.owner.map OwnerRec.addr)
  let pay := optPtr (z.owner.map fun o => (o.dst d).node)
  let t := (s.put 5 w).put 15 pay
  have fixed : Keep s t := by
    refine ⟨rfl,?_⟩
    intro j _ ne n'
    simp [t,Store.put,n',ne]
  refine ⟨t,_,_,?_,fixed,rfl,lk,?_⟩
  · cases own : z.owner with
    | none => simp +decide [test,Step.exec,cur,part.read lk,siteRow,own,Store.put,zero,t,w,pay,optPtr]
    | some o =>
      have rd := part.read (owner_access g m own).2.1
      cases d <;> simp +decide [test,Step.exec,cur,part.read lk,siteRow,own,Store.put,zero,t,w,
        pay,optPtr,endpoint,rd,ownerRow,OwnerRec.dst]
  rw [fixed.reg 22 (by decide) (by decide) (by decide),pivot,cur,match_iff g m]
  change pay = _ ↔ _
  cases e : z.owner <;> simp [contact,e,pay,optPtr]

theorem seek_exec (g : Graph x r h) (part : Split s.heap h f) (cur : cursor x (s.reg 0))
    (zero : s.reg 8 = .nil) (pivot : s.reg 22 = .ptr v.node) (d back : Bool) (n : ℕ) :
    ∃ t, (seek d back n).exec s = some t ∧ Keep s t ∧
      (found x v d (t.reg 0) ∨ (t.reg 0 = .nil ∧ ¬reachable x v d back (s.reg 0) n)) := by
  induction n generalizing s with
  | zero =>
    refine ⟨_,rfl,Keep.zero s .nil,.inr ⟨rfl,?_⟩⟩
    rintro ⟨_,_,_,p⟩;generalize e : s.reg 0 = u at p;cases p
  | succ n ih =>
    rcases cur with nil|⟨z,m,ptr⟩
    · refine ⟨s,by simp [seek,Step.exec,zero,nil],⟨rfl,fun _ _ _ _ => rfl⟩,.inr ⟨nil,?_⟩⟩
      rw [nil];rintro ⟨_,_,_,p⟩;cases p
    have ne : s.reg 0 ≠ s.reg 8 := by simp [ptr,zero]
    obtain ⟨a,p,q,go,keep,pos,lk,iff⟩ := test_exec g part m ptr zero pivot d
    rw [seek,Step.exec,ite_eq_right ne,Step.exec,go,Option.bind_some,Step.exec]
    by_cases e : a.reg 15 = a.reg 22
    · rw [ite_eq_left e]
      exact ⟨a,rfl,keep,.inl (pos.symm ▸ iff.mp e)⟩
    rw [ite_eq_right e,Step.exec]
    obtain ⟨valid,tail⟩ := advance (v:=v) (d:=d) (k:=n) g m lk back
    let b := a.put 0 ((siteRow z p q) (link back))
    have same : Keep s b := keep.trans (Keep.zero ..)
    obtain ⟨t,run,out,done_⟩ := ih (s:=b) (by rw [same.heap];exact part) valid
      ((same.reg 8 (by decide) (by decide) (by decide)).trans zero)
      ((same.reg 22 (by decide) (by decide) (by decide)).trans pivot)
    refine ⟨t,?_,same.trans out,done_.imp_right fun ⟨nil,miss⟩ => ⟨nil,fun hit => ?_⟩⟩
    · simp only [Step.exec,pos,ptr,keep.heap,part.read lk];exact run
    rw [ptr] at hit iff
    exact (tail hit).elim (fun h => e (iff.mpr h)) miss

end DCH.Unified.Merger.DisjointCoreFront.Guard
