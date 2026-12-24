module

public import DCH.Unified.Merger.SiteWorklist.Collect
public import DCH.Unified.Merger.SiteWorklist.Finish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Harvest
open Fusion

variable {s : State} {base g f h : Rows 10} {x : Site} {xs ys : List Site}
    {bs : List Span} {i : ℕ}

def Queue (base : Rows 10) (s : State) (xs ys : List Site) (bs : List Span) :=
  s.reg 33 = .nil ∧ ∃ g f, WorklistRep base (s.reg 32) ys g ∧
    Link g (s.reg 34) bs f ∧ WorklistRep f (s.reg 35) xs s.heap

theorem underneath {v w : Word} (a : WorklistRep f v xs g) (b : Link g w bs h) :
    ∃ k, Link f w bs k ∧ WorklistRep k v xs h := by
  induction b with
  | nil => exact ⟨_,.nil,a⟩
  | cons _ fresh ih =>
    obtain ⟨k,link,rep⟩ := ih
    exact ⟨_,.cons link (fun m => fresh (rep.sub m)),rep.addRow fresh _⟩

def gather : Code := .seq 33 (collect.toRoutine 33) (fold.toRoutine 33)

theorem gather_runs {a b : Row} (q : Queue base s (x::xs) ys bs) (ends : Ends base x a b)
    (mode : x.cell.closed = true) (nil : x.cell.splitterHandle = .nil) :
    ∃ t, gather.Runs s t (collect.cost+1+fold.cost) (s.size+1) ∧
      Queue base t xs ys (put (encode x a b) bs) := by
  obtain ⟨z,g,f,out,spans,pending⟩ := q
  generalize cur : s.reg 35 = p at pending
  generalize heap : s.heap = y at pending
  cases pending with
  | @cons i _ _ tree rest one tail _ fresh =>
    have emp : tree = ∅ := by
      simp only [Site.Owns,mode,ite_true] at one
      obtain ⟨_,h⟩ := one
      rcases h with ⟨_,_,_,e⟩|⟨_,_,_,⟨_,_,p,_⟩,_⟩
      · exact e
      simp [nil] at p
    subst tree
    rw [Finmap.empty_union] at fresh heap
    obtain ⟨k,todo,links⟩ := spans.move tail
    have data : Ends rest x a b := by
      obtain ⟨⟨p,l,r⟩,⟨q,u,v⟩⟩ := ends
      have inc : Seed.Contains base rest :=
        fun _ _ lk => links.lookup _ _ (todo.includes _ _ (out.includes _ _ lk))
      exact ⟨⟨p,l,inc _ _ r⟩,⟨q,u,inc _ _ v⟩⟩
    let u := pack s rest x a b
    have go := collect_runs data cur z heap fresh
    have n : u.reg 33 = .nil := z
    have acc : Link k (u.reg 34) bs rest := links
    obtain ⟨t,r,p,nil',e,post⟩ := fold_keep (s:=u) (w:=s.reg 32) (x:=encode x a b)
      (i:=rest.keys.sup Nat.succ) rfl n rfl (FingerTree24Mut.fresh_notMem_heap _) acc
    obtain ⟨v,l,pending⟩ := underneath todo post
    have sz : u.size ≤ s.size+1 := go.output_size
    exact ⟨t,(Routine.seq_runs 33 go r).mono le_rfl (by omega),nil',g,v,
      by rw [p];exact out,l,by rw [e];exact pending⟩

def forward : Micro := .seqList [.read 35 0 6,.write 35 0 32,.copy 35 32,.copy 6 35]

theorem forward_runs (q : Queue base s (x::xs) ys bs) :
    ∃ t, (forward.toRoutine 33).Runs s t 7 s.size ∧
      Queue base t xs (archived x (s.reg 32)::ys) bs := by
  obtain ⟨z,g,f,out,spans,pending⟩ := q
  generalize cur : s.reg 35 = p at pending
  generalize heap : s.heap = y at pending
  cases pending with
  | @cons i _ _ tree rest one tail d fresh =>
    let u := archived x (s.reg 32)
    let t : State := ⟨(((s.put 6 x.cell.nextSite).put 32 (.ptr i)).put 35 x.cell.nextSite).reg,
      (tree ∪ rest).insert i u.cell.row⟩
    have upd : Function.update x.cell.row 0 (s.reg 32) = u.cell.row := by
      funext j;fin_cases j <;> simp [u,archived,SiteRow.row]
    have h : x.cell.row 0 = x.cell.nextSite := rfl
    have ev : forward.exec s = some t := by
      simp +decide [forward,Step.seqList,Step.exec,Store.put,cur,heap,h,upd,t]
    have df : tree.Disjoint f := fun j m n => d j m (tail.sub n)
    have dg : tree.Disjoint g := fun j m n => df j m (spans.sub n)
    have nf : i ∉ tree ∪ f := fun m => fresh ((tail.grow d).sub m)
    have ng : i ∉ tree ∪ g := fun m => nf ((spans.extend df).sub m)
    exact ⟨t,(Step.sound _ _ ev).1,z,_,_,.cons one out dg ng,
      (spans.extend df).grow nf u.cell.row,(tail.grow d).addRow fresh u.cell.row⟩

end Harvest

end DCH.Unified.Merger.SiteWorklist
