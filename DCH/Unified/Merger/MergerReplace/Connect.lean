module

public import DCH.Unified.Merger.MergerReplace.Forest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Splice

def first : List Cell → Word → Word
  | [], w => w
  | c::_, _ => .ptr c.addr

/-- The fresh part of the source chain ends at the old successor. -/
def Linked (h : Rows 10) (tail : Word) : List Cell → Prop
  | [] => True
  | c::cs => (∃ r, h.lookup c.addr = some r ∧ r 0 = .ptr c.base ∧
      r 1 = first cs tail) ∧ Linked h tail cs

def advance : Step 16 10 := .seqList [.read 0 1 2,
  .ifEq 2 8 (.write 0 1 12) .skip,.copy 2 0]
def connect : CertRefine.Program := repeatWhileNeq 0 8 8 (advance.toRoutine 8)

variable {h f : Rows 10} {xs : List Cell} {s : Mem}

theorem connect_runs (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (src : Copy.Source h (.report 1) xs) (cur : s.reg 0 = head xs)
    (nd : (xs.map Cell.addr).Nodup) (nil : s.reg 8 = .nil) :
    ∃ t g, connect.Runs s t (8*xs.length+1) s.size ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ g.keys = h.keys ∧
      Linked g (s.reg 12) xs ∧ t.reg 9 = s.reg 9 ∧
      (∀ i, i ∉ xs.map Cell.addr → g.lookup i = h.lookup i) ∧
      ∀ i r, h.lookup i = some r → ∃ v, g.lookup i = some v ∧
        ∀ j : Fin 10, j ≠ 1 → v j = r j := by
  induction xs generalizing s with
  | nil =>
    exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,sep,rfl,trivial,rfl,
      fun _ _ => rfl,fun _ r lk => ⟨r,lk,fun _ _ => rfl⟩⟩
  | cons c cs ih =>
    obtain ⟨⟨r,rd,b,n⟩,_,tail⟩ := src
    change r 1 = head cs at n
    change s.reg 0 = .ptr c.addr at cur
    have mem : c.addr ∈ h := Finmap.mem_of_lookup_eq_some rd
    have lk : s.heap.lookup c.addr = some r := by
      rw [heap,Finmap.lookup_union_left mem,rd]
    have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,nil]
    cases cs with
    | nil =>
      let v := Function.update r 1 (s.reg 12)
      let t : Mem := ⟨((s.put 2 .nil).put 0 .nil).reg,s.heap.insert c.addr v⟩
      have ev : advance.exec s = some t := by
        simp +decide [advance,Step.exec,Step.seqList,cur,lk,n,nil,head,v,t,Store.put]
      have go : (advance.toRoutine 8).Runs s t 6 s.size := (Step.sound _ _ ev).1
      have end_ : connect.Runs t t 1 t.size :=
        whileNeq_done (by simp +decide [t,Store.put,nil])
      have sz := go.output_size
      refine ⟨t,h.insert c.addr v,(whileNeq_step ne go end_).mono le_rfl (by omega),?_,
        rows_disjoint_insert_left sep (sep _ mem),by rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr mem)],
        ⟨⟨v,Finmap.lookup_insert _,by simp [v,b],by simp [v,first]⟩,trivial⟩,
        by simp +decide [t,Store.put],?_,?_⟩
      · change s.heap.insert c.addr v = _
        rw [heap,Finmap.insert_union]
      · intro i m
        exact Finmap.lookup_insert_of_ne _ (by simpa using m)
      intro i z l
      by_cases e : i = c.addr
      · subst i
        obtain rfl := Option.some.inj (l.symm.trans rd)
        exact ⟨v,Finmap.lookup_insert _,fun _ m => Function.update_of_ne m _ _⟩
      exact ⟨z,(Finmap.lookup_insert_of_ne _ e).trans l,fun _ _ => rfl⟩
    | cons y ys =>
      let u := (s.put 2 (.ptr y.addr)).put 0 (.ptr y.addr)
      have ev : advance.exec s = some u := by
        simp +decide [advance,Step.exec,Step.seqList,cur,lk,n,nil,head,u,Store.put]
      have go : (advance.toRoutine 8).Runs s u 6 s.size := (Step.sound _ _ ev).1
      obtain ⟨new,uniq⟩ := List.nodup_cons.mp nd
      obtain ⟨t,g,run,out,dis,key,links,save,keep,same⟩ := ih (s:=u) heap tail
        (by simp [u,Store.put,head]) uniq (by simp +decide [u,Store.put,nil])
      have sz := go.output_size
      rw [show u.reg 12 = s.reg 12 by simp +decide [u,Store.put]] at links
      exact ⟨t,g,(whileNeq_step ne go run).mono (by simp;omega) (by omega),
        out,dis,key,⟨⟨r,(keep _ new).trans rd,b,n⟩,links⟩,
        save.trans (by simp +decide [u,Store.put]),fun i m => keep i (fun z => m (.tail _ z)),same⟩

end Splice

end DCH.Unified.Merger.MergerReplace
