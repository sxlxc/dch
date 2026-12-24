module
public import DCH.Unified.Merger.SiteWorklistFast.Consume
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical
open SiteWorklist.Inversion (Strip finger order Fixed Checked witness)
namespace Inversion
open PerturbCmp SymbolicApply
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
open FingerTree24Mut (C_pot_del C_del)

/-- Keep the composite machine constant symbolic during kernel reduction. -/
theorem unitExists : ∃ n : ℕ, n = SiteWorklist.Ray.fee + Color.clock + SplitterFast.C_mut + 60 :=
  ⟨_,rfl⟩
def deletionCredit := Classical.choose unitExists
theorem unit_eq : deletionCredit = SiteWorklist.Ray.fee + Color.clock + SplitterFast.C_mut + 60 :=
  Classical.choose_spec unitExists

def spentOuter (d : Strip) := d.outer.length - d.rest.length
def walkFund (xs : List Item) (p : ℕ) := fund xs p + deletionCredit*xs.length

theorem fee_eq (d : Strip) :
    fee d = SiteWorklist.Ray.fee*spentOuter d + SiteWorklist.Ray.fee + Color.clock + 24 := by
  rw [fee,Strip.paid,Nat.mul_succ,spentOuter]

/-- The walk reports either exhaustion or the first sample where the
strict inverted relation ceases to hold. The two incident edges remain
addressable through the endpoint payloads. -/
inductive Walked (t : Splitter.Mem) : Word → List Item → List Strip → List Item → ℕ → Prop
  | endOfChain {prev} (last : t.reg 30 = prev) : Walked t prev [] [] [] 0
  | crossing {prev x xs d ds} (last : t.reg 30 = prev)
      (stop : ¬ Strip.advance d) (point : t.reg 1 = witness x d)
      (next : t.reg 6 = x.payload) (before : t.reg 3 = SiteWorklist.Ray.previous d.incoming .nil d.outer) :
      Walked t prev (x::xs) (d::ds) (x::xs) (spentOuter d)
  | pass {prev x xs d ds zs bill} (inv : Strip.advance d)
      (rest : Walked t (Item.payload x) xs ds zs bill) :
      Walked t prev (x::xs) (d::ds) zs (spentOuter d+bill)

variable {s t : Splitter.Mem} {xs ys : List Item} {p : ℕ} {h f : Rows 10}
    {d : Strip} {b : Bool} {x : Item}

theorem stopped (tree : SplitterFast.Ready s xs p h f) (ord : order b xs = x::ys)
    (scan : Run (inspectStrip b) s t (fee d-5) s.size) (k : Checked s t x d)
    (stop : ¬d.advance) (go : s.reg 29 ≠ .nil) :
    Run (walk b) s t (fee d+5) s.size := by
  have live : s.reg (finger b) ≠ s.reg 27 := by simp [(head tree ord).1,tree.null]
  have eq : t.reg 2 = t.reg 27 := by rw [(keepTree k.toFixed tree).null];exact not_ne_iff.mp (mt k.bit.mp stop)
  have sz : t.size = s.size := congrArg (fun h : Rows 10 => h.keys.card) k.heap
  have ne : s.reg 29 ≠ s.reg 27 := by rw [tree.null];exact go
  have nil := k.nil.trans (keepTree k.toFixed tree).null.symm
  have min : 5 ≤ fee d := by unfold fee;omega
  exact (moreLoop ne (Run.no live (scan.seq (Run.yes eq (lifted (Routine.skip_runs t)))))
    (doneLoop nil)).mono (by omega) (by omega)

private theorem payAux {w y a b c n l r m u h j i : ℕ}
    (charge : w+2+b ≤ a+(r*l+r+h+24)+m+8)
    (cost : y+c ≤ b+u*n+r*j+u) (e : u = r+h+m+60) (len : i = n+1) :
    w+2+y+c ≤ a+u*i+r*(l+j)+u := by rw [len,Nat.mul_succ,Nat.mul_add]; omega

private theorem payPass {zs us : List Item} {q r w y bill : ℕ}
    (len : xs.length = zs.length+1)
    (charge : w+2+fund zs q ≤ fund xs p+fee d+SplitterFast.C_mut+8)
    (cost : y+walkFund us r ≤ walkFund zs q+SiteWorklist.Ray.fee*bill+deletionCredit) :
    w+2+y+walkFund us r ≤ walkFund xs p+SiteWorklist.Ray.fee*(spentOuter d+bill)+deletionCredit := by
  rw [fee_eq] at charge
  unfold walkFund at cost ⊢
  exact payAux (l:=spentOuter d) (r:=SiteWorklist.Ray.fee) (h:=Color.clock)
    (m:=SplitterFast.C_mut) (a:=fund xs p) (c:=fund us r + deletionCredit*us.length) (u:=deletionCredit) (n:=zs.length) (j:=bill) (b:=fund zs q) charge cost unit_eq len

private theorem stopAux {a l r m h u : ℕ} (e : u = r+h+m+60) :
    l+r+h+24+5+a ≤ a+l+u := by omega

private theorem endPay (a r h u : ℕ) (e : u = h+60) : 5+a ≤ a+r*0+u := by omega

theorem walk_runs (tree : SplitterFast.Ready s xs p h f) (ord : order b xs = ys)
    {ds : List Strip} (data : List.Forall₂ (fun x d => Strip.Stored d f b x) ys ds)
    (go : s.reg 29 ≠ .nil) :
    ∃ t zs q g w bill, Run (walk b) s t w s.size ∧ SplitterFast.Ready t zs q g f ∧
      t.reg 29 = .nil ∧ Walked t (s.reg 30) ys ds (order b zs) bill ∧
      w+walkFund zs q ≤ walkFund xs p+SiteWorklist.Ray.fee*bill+deletionCredit := by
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
    exact ⟨t,[],p,h,5,0,(moreLoop ne st (doneLoop (nil.trans (keepTree fx tree).null.symm))).mono
      le_rfl (by omega),keepTree fx tree,nil,by rw [ord];exact .endOfChain rfl,endPay _ _ (SiteWorklist.Ray.fee + Color.clock + SplitterFast.C_mut) deletionCredit unit_eq⟩
  | @cons x d ys ds store _ ih =>
    obtain ⟨u,scan,k⟩ := inspect_runs tree ord store go
    by_cases cont : d.advance
    · obtain ⟨v,zs,q,g,w,run,sz,tr,e,more,pay,charge⟩ := consume_runs tree ord scan k cont
      obtain ⟨t,us,r,a,y,bill,fin,out,nil,hist,cost⟩ := ih tr e more (by rw [tr.null];exact more)
      rw [pay] at hist
      have len : xs.length = zs.length+1 := by
        have h := congrArg List.length ord
        have h' := congrArg List.length e
        cases b <;> simp [order] at h h' <;> omega
      refine ⟨t,us,r,a,_,_,(moreLoop ne run fin).mono le_rfl (by omega),out,nil,
        .pass cont hist,?_⟩
      exact payPass len charge cost
    refine ⟨u,xs,p,h,_,spentOuter d,stopped tree ord scan k cont go,keepTree k.toFixed tree,k.nil,
      by rw [ord];exact .crossing (k.same 30 (by decide)) cont k.cur k.pivot k.prev,?_⟩
    rw [fee_eq]
    exact stopAux (r:=SiteWorklist.Ray.fee) (h:=Color.clock) (m:=SplitterFast.C_mut) (u:=deletionCredit) unit_eq

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
