module

public import DCH.Parametric.PageCollectMachine
public import DCH.Parametric.PageOverflowMachine
import Mathlib.Tactic

/-! Complete the two-child page-repair branch. The physical child
handles supply the new tips, the zipper supplies unchanged siblings,
and a tree traversal feeds the actual collection into the packer. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRepairMachine
open BTree PointerMachine Merger.Physical.BridgeCode PageEditMachine
open PageCollectMachine (Indexed items weight)
open PageOverflowMachine (Packed)
open scoped Classical

abbrev Mem := PointerMachine.Store 30 4
abbrev Code := Script 30 4

def init : Code := ops [.read 0 3 0,.read 1 3 1,.assignment (.copy 0 24),.assignment (.copy 1 25)]
def two : Routine 30 4 := .seq 0 (init.code 0) (.seq 0 (link.bank 14)
  (.seq 0 (PageEditMachine.close.bank 10) (.seq 0 (PageCollectMachine.program.bank 6) PageOverflowMachine.program)))

private theorem joined {α} {addr : α → ℕ} {h l r} (left : Indexed addr h l) (right : Indexed addr h r) :
    Indexed addr h (RecordKeys.Page.link l r) := by
  intro e he
  exact (List.mem_append.mp he).elim (left e) (right e)

private theorem close_index {α : Type} {addr : α → ℕ} {h}
    (fs : List (RecordKeys.Page.Frame α)) (p : RecordKeys.Page α) (idx : Indexed addr h p)
    (all_ : ∀ f ∈ fs,Indexed addr h (sibling f)) :
    Indexed addr h (RecordKeys.Page.close fs p).ret := by
  induction fs generalizing p with
  | nil => exact idx
  | cons f fs ih =>
    apply ih _ _ (fun g hg => all_ g (List.mem_cons_of_mem _ hg))
    cases f with
    | left r => exact joined idx (all_ _ List.mem_cons_self)
    | right l => exact joined (all_ _ List.mem_cons_self) idx

private theorem weight_items {α : Type} (p : RecordKeys.Page α) : weight p+1=2*(items p).length := by
  induction p with
  | tip e => rfl
  | fork _ _ _ _ l r il ir => simp only [PageCollectMachine.weight,items,List.length_append];omega

/-- Run the split-child case of `RecordKeys.Store.repair` on the shared
heap, including its arity comparison, the traversal collecting entries,
the split at the degree, and every packing pass. -/
theorem two_runs {α : Type} (addr : α → ℕ) (s : Mem) (g : ℕ) (st : RecordKeys.Store α)
    (focus : RecordKeys.Page.Focus α) (a b : RecordKeys.Item α) {w}
    (aArg : s.reg 0=.ptr (addr a.data)) (bArg : s.reg 1=.ptr (addr b.data))
    (aIdx : Indexed addr s.heap (.tip a)) (bIdx : Indexed addr s.heap (.tip b))
    (frames : Frames addr s.heap w focus.path) (cursor : s.reg 16=w)
    (siblings : ∀ f∈focus.path,Indexed addr s.heap (sibling f))
    (degree : s.reg 26=.scalar (g : ℝ)) (arity : s.reg 27=.scalar (st.arity : ℝ)) :
    let n := (PageOverflowMachine.editedItems focus a b).length
    ∃ u, two.Runs s u (120*focus.path.length+776*n+230) (s.size+2*focus.path.length+18*n+3) ∧
      Packed addr u (st.repair g focus (.two a b)).ret ∧ Kept s.heap u.heap ∧
      u.size≤s.size+2*focus.path.length+18*n+3 := by
  obtain ⟨ra,i,al,ai,av⟩ := aIdx a (by simp [items])
  obtain ⟨rb,j,bl,bj,bv⟩ := bIdx b (by simp [items])
  let t := (((s.put 0 (.ptr i)).put 1 (.ptr j)).put 24 (.ptr i)).put 25 (.ptr j)
  have ev : init.exec s=some t := by
    simp [init,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,aArg,bArg,al,ai,bl,bj,t]
  let mid := RecordKeys.Page.link (.tip a) (.tip b)
  obtain ⟨m,k,lrun,linkPtr,stored,k₁,s₁⟩ := link_runs addr (t.base (K:=14)) (.tip a) (.tip b) av bv rfl rfl
  let y := m.extend (t.extra (R:=16) (K:=14))
  have link_ := link.bank_runs (t.extra (R:=16) (K:=14)) lrun
  rw [Store.extend_base] at link_
  let p := (RecordKeys.Page.close focus.path mid).ret
  obtain ⟨c,d,crun,closePtr,closed,k₂,s₂⟩ := close_runs addr (y.base (K:=10)) mid stored (frames.mono k₁) linkPtr cursor
  let v := c.extend (y.extra (R:=20) (K:=10))
  have close_ := PageEditMachine.close.bank_runs (y.extra (R:=20) (K:=10)) crun
  rw [Store.extend_base] at close_
  have idx : Indexed addr v.heap p := ((close_index focus.path mid (joined aIdx bIdx) siblings).mono k₁).mono k₂
  obtain ⟨z,w,walk,head,stream,k₃,s₃⟩ := PageCollectMachine.collect_runs addr (v.base (K:=6)) p closed closePtr idx
  let h := z.extend (v.extra (R:=24) (K:=6))
  have collect_ := PageCollectMachine.program.bank_runs (v.extra (R:=24) (K:=6)) walk
  rw [Store.extend_base] at collect_
  have stay : Kept s.heap h.heap := fun i r lk => k₃ i r (k₂ i r (k₁ i r lk))
  obtain ⟨u,final,out,ku,su⟩ := PageOverflowMachine.overflow_runs addr h g st focus a b
    (av.mono stay) (bv.mono stay) stream rfl rfl head degree arity
  have run := Routine.seq_runs 0 (init.sound 0 ev).1 (Routine.seq_runs 0 link_ (Routine.seq_runs 0 close_
    (Routine.seq_runs 0 collect_ final)))
  let n := (PageOverflowMachine.editedItems focus a b).length
  have count : weight p+1=2*n := by
    change weight p+1=2*(p.collect []).ret.length
    simpa [PageCollectMachine.collect_items] using weight_items p
  have ys : y.size=s.size+2 := s₁
  have vs : v.size=y.size+2*focus.path.length := s₂
  have hs : h.size≤v.size+2*weight p+1 := s₃
  change u.size≤h.size+14*n at su
  refine ⟨u,run.mono ?_ ?_,out,fun i r lk => ku i r (stay i r lk),?_⟩
  · change 8+1+(90+1+(120*focus.path.length+6+1+(52*weight p+26+1+(672*n+88))))≤120*focus.path.length+776*n+230
    omega
  · change max s.size (max (s.size+2) (max (y.size+2*focus.path.length) (max (v.size+2*weight p+1) (h.size+14*n))))≤s.size+2*focus.path.length+18*n+3
    omega
  · change u.size≤s.size+2*focus.path.length+18*n+3;omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRepairMachine
