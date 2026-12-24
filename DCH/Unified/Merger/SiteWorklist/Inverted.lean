module

public import DCH.Unified.Merger.SiteWorklist.Consume
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion
open PerturbCmp SymbolicApply
open Splitter (OpenTreeRep)
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
open FingerTree24Mut (C_pot_del C_del)

/-- The walk reports either exhaustion or the first sample where the
strict inverted relation ceases to hold. The two incident edges remain
addressable through the endpoint payloads. -/
inductive Walked (t : Splitter.Mem) : Word → List Item → List Strip → List Item → ℕ → Prop
  | endOfChain {prev} (last : t.reg 30 = prev) : Walked t prev [] [] [] 5
  | crossing {prev x xs d ds} (last : t.reg 30 = prev)
      (stop : ¬ Strip.advance d) (point : t.reg 1 = witness x d)
      (next : t.reg 6 = x.payload) (before : t.reg 3 = Ray.previous d.incoming .nil d.outer) :
      Walked t prev (x::xs) (d::ds) (x::xs) (fee d+5)
  | pass {prev x xs d ds zs bill} (inv : Strip.advance d)
      (rest : Walked t (Item.payload x) xs ds zs bill) :
      Walked t prev (x::xs) (d::ds) zs (fee d+C_del+20+bill)

variable {s t : Splitter.Mem} {xs ys : List Item} {p : ℕ} {h f : Rows 10}
    {d : Strip} {b : Bool} {x : Item}

theorem stopped (tree : OpenTreeRep s xs p h f) (ord : order b xs = x::ys)
    (scan : Run (inspectStrip b) s t (fee d-5) s.size) (k : Checked s t x d)
    (stop : ¬d.advance) (go : s.reg 29 ≠ .nil) :
    Run (walk b) s t (fee d+5) s.size := by
  have live : s.reg (finger b) ≠ s.reg 27 := by simp [(head tree ord).1,tree.null]
  have eq : t.reg 2 = t.reg 27 := by rw [(k.tree tree).null];exact not_ne_iff.mp (mt k.bit.mp stop)
  have sz : t.size = s.size := congrArg (fun h : Rows 10 => h.keys.card) k.heap
  have ne : s.reg 29 ≠ s.reg 27 := by rw [tree.null];exact go
  have nil := k.nil.trans (k.tree tree).null.symm
  have min : 5 ≤ fee d := by unfold fee;omega
  exact (moreLoop ne (Run.no live (scan.seq (Run.yes eq (lifted (Routine.skip_runs t)))))
    (doneLoop nil)).mono (by omega) (by omega)

theorem walk_runs (tree : OpenTreeRep s xs p h f) (ord : order b xs = ys)
    {ds : List Strip} (data : List.Forall₂ (fun x d => Strip.Stored d f b x) ys ds)
    (go : s.reg 29 ≠ .nil) :
    ∃ t zs q g w bill, Run (walk b) s t w s.size ∧ OpenTreeRep t zs q g f ∧
      t.reg 29 = .nil ∧ Walked t (s.reg 30) ys ds (order b zs) bill ∧
      w+C_pot_del*q ≤ C_pot_del*p+bill := by
  have ne : s.reg 29 ≠ s.reg 27 := by rw [tree.null];exact go
  induction data generalizing s xs p h with
  | nil =>
    have e : xs = [] := by cases b <;> simpa [order] using ord
    subst xs
    let t := s.put 29 .nil
    have clear : ((Step.clear 29 : Splitter.Micro).toRoutine 27).Runs s t 1 s.size :=
      (Step.sound _ _ rfl).1
    have eq : s.reg (finger b) = s.reg 27 := by
      cases b <;> simp [finger,tree.null,tree.left,tree.right,firstPtr,lastPtr,FingerTree24Mut.optPtr]
    have st : Run (body b) s t 2 s.size := (Run.yes eq (lifted clear)).mono le_rfl (by simp)
    have fx : Fixed s t := ⟨rfl,fun i hi => Function.update_of_ne (by omega : i ≠ 29) ..⟩
    have nil : t.reg 29 = .nil := by simp [t,Store.put]
    have sz : t.size = s.size := rfl
    exact ⟨t,[],p,h,5,5,(moreLoop ne st (doneLoop (nil.trans (fx.tree tree).null.symm))).mono
      le_rfl (by omega),fx.tree tree,nil,by rw [ord];exact .endOfChain rfl,by omega⟩
  | @cons x d ys ds store _ ih =>
    obtain ⟨u,scan,k⟩ := inspect_runs tree ord store go
    by_cases cont : d.advance
    · obtain ⟨v,zs,q,g,w,run,sz,tr,e,more,pay,charge⟩ := consume_runs tree ord scan k cont
      obtain ⟨t,us,r,a,y,bill,fin,out,nil,hist,cost⟩ := ih tr e more (by rw [tr.null];exact more)
      rw [pay] at hist
      exact ⟨t,us,r,a,_,_,(moreLoop ne run fin).mono le_rfl (by omega),out,nil,
        .pass cont hist,by omega⟩
    exact ⟨u,xs,p,h,_,fee d+5,stopped tree ord scan k cont go,k.tree tree,k.nil,
      by rw [ord];exact .crossing (k.same 30 (by decide)) cont k.cur k.pivot k.prev,by omega⟩

end Inversion

end DCH.Unified.Merger.SiteWorklist
