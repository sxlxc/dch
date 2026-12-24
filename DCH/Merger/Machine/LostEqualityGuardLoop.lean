module

public import DCH.Merger.Machine.LostEqualityPopGuard

/-! Drain the guard chain from right to left. Every iteration reads
four fields, allocates one site, then tests the next pointer. All
allocation, link and order claims refer to the same execution. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical
variable {h k : Storage} {P : Set ℕ} {pub : Point→EndRow} {owner : SiteKey→ℕ}
  {ds : List Draft} {d : Draft} {xs : List SiteRow} {rs : Stamps} {stop : Word}

def guardCheck : Code := .branch (.equal 80 5) (set 87 0) (set 87 1)
def guardLoop : Routine R F := .repeatWhile (.less 19 87) 5 (.seq 5 popGuard (guardCheck.code 5))
def guardFlag (s : Mem) := Word.scalar (if s.reg 80=s.reg 5 then 0 else 1)
def loopSafe (j : Reg) := j∉[52,64,70,71,72,73,80,87]

theorem guard_check (s : Mem) : guardCheck.exec s=some (s.put 87 (guardFlag s)) := by
  by_cases eq : s.reg 80=s.reg 5 <;> simp [guardFlag,guardCheck,Script.exec,Comparison.target,eq,BridgeCode.set,assign,Atom.exec,Assignment.eval]

theorem append_allocations {a b c : Storage} {as_ bs} (one : Allocated a b as_) (two : Allocated b c bs) :
    Allocated a c (bs++as_) := by
  induction two with
  | nil => exact one
  | push _ i rec fresh ih => exact .push ih i rec fresh

theorem guard_loop (s : Mem) (ds : List Draft) (pending : Pending s.heap owner pub ds)
    (data : ∀d∈ds,Draft.Ready s.heap P pub d) (reserved : ∀i∈P,i∈s.heap.keys)
    (alive : Readable stop s.heap) (acc : List Draft)
    (built : Built s.heap P owner pub stop acc xs rs)
    (cur : s.reg 80=guardHead owner ds) (top : s.reg 52=headTo stop xs)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (test : s.reg 87=guardFlag s) :
    ∃(t : Mem) (out : List SiteRow) (stamps : Stamps),guardLoop.Runs s t (30*ds.length+1) (s.size+ds.length) ∧
      Allocated s.heap t.heap (out.map SiteRow.addr) ∧
      Built t.heap P owner pub stop (ds.reverse++acc) (out++xs) (stamps++rs) ∧
      t.reg 52=headTo stop (out++xs) ∧ t.reg 80=.nil ∧ ∀j,loopSafe j → t.reg j=s.reg j := by
  induction ds generalizing s acc xs rs with
  | nil =>
    have no : (Comparison.less (19 : Reg) 87).target s=some false := by
      simp [Comparison.target,test,guardFlag,cur,guardHead,nil_,zero]
    exact ⟨s,[],[],(Routine.while_done no).mono (by decide) (by simp),.nil,built,top,cur,fun _ _ => rfl⟩
  | cons d ds ih =>
    have more : (Comparison.less (19 : Reg) 87).target s=some true := by
      simp [Comparison.target,test,guardFlag,cur,guardHead,nil_,zero]
    obtain ⟨u,v,run,al,next,head_,advance,kept⟩ := pop_guard s d _ pending.1 (data _ List.mem_cons_self)
      reserved alive built cur top
    let w := u.put 87 (guardFlag u)
    have hold (j) (m : loopSafe j) : w.reg j=s.reg j := by
      simp only [loopSafe,List.mem_cons,List.not_mem_nil,or_false,not_or] at m
      exact (Function.update_of_ne (by intro e;subst j;tauto : j≠87) ..).trans (kept j (by simp [m]))
    have step : w.size=s.size+1 := al.size
    have test' : w.reg 87=guardFlag w := rfl
    obtain ⟨t,out,stamps,rest,more_,formed,head,last,back⟩ := ih w (pending.2.allocated al)
      (fun _ m => Draft.Ready.allocated al (data _ (.tail _ m))) (fun i m => base_live al (reserved i m))
      (Readable.allocated al alive) (d::acc) next advance head_ ((hold _ (by unfold loopSafe;decide)).trans nil_)
      ((hold _ (by unfold loopSafe;decide)).trans zero) test'
    have body := Routine.seq_runs 5 run (guardCheck.sound 5 (guard_check u)).1
    have call := Routine.while_step (reg:=5) more body rest
    refine ⟨t,out++[v],stamps++[(v.addr,owner d.key)],call.mono ?_ ?_,?_,?_,?_,last,
      fun j m => (back _ m).trans (hold _ m)⟩
    · change (25+1+2)+2+(30*ds.length+1)≤30*(ds.length+1)+1
      omega
    · change max (max s.size (max (s.size+1) w.size)) (max w.size (w.size+ds.length))≤s.size+(ds.length+1)
      omega
    · rw [List.map_append]
      exact append_allocations al more_
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using formed
    · simpa only [List.append_assoc,List.singleton_append] using head

end DCH.Merger.Physical.PaperReplace.EqualityIndex
