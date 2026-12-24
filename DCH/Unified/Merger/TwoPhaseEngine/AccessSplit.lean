module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessMiddle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase CertRefine
open TieBookWrapper (Heap Row Split)
open scoped Classical

open PerturbCmp Divide
variable {f g : Heap}
theorem Facing.mono {high v n} (a : Facing f high v n) (inc : Seed.Contains f g) : Facing g high v n := by
    obtain ⟨cache,⟨row,lk,ptr⟩,adj⟩ := a
    refine ⟨cache.mono inc,⟨row,inc _ _ lk,ptr⟩,fun w m => ?_⟩
    obtain ⟨cw,u,lu,k⟩ := adj w m
    exact ⟨cw.mono inc,u,inc _ _ lu,k⟩

theorem splitChildren_runs {s : State} {a b : SiteData} {v prev next : Loc}
    {xs ys : List TaggedPoint} (left : Ports (low s) true a) (right : Ports (low s) false b)
    (pivot : (low s).reg 3 = .ptr v.cache)
    (lo : Facing s.heap true v (some prev)) (hi : Facing s.heap false v (some next))
    (rev : Path s.heap true ((low s).reg 12) ((low s).reg 13) xs.reverse)
    (fwd : Path s.heap false ((low s).reg 13) ((low s).reg 12) ys) :
    ∃ t u i j k l m n,
      let x := child true a (pending true v next l m) n
      let y := child false b (pending false v prev i j) k
      splitChildren.Runs s t 95 (s.size+6) ∧ saved t = saved s ∧
      Built (low s) u false b v prev i j k ∧ Built u (low t) true a v next l m n ∧
      (low t).reg 26 = .ptr x.addr ∧ field t.heap x.addr 9 = .ptr y.addr ∧
      field t.heap y.addr 9 = (low s).reg 26 ∧
      sliceLen t.heap (true,x) + sliceLen t.heap (false,y) = (xs ++ ys).length ∧
      archiveReserve [x,y] = archiveReserve [a,b] := by
  obtain ⟨u,i,j,k,one,r⟩ := Access.make_runs right pivot lo
  obtain ⟨w,l,m,n,two,e⟩ := Access.make_runs (left.keep r.kept)
    ((r.kept 3 (by decide) (by decide)).trans pivot) (hi.mono r.frame)
  have go : both.Runs (low s) w 95 (s.size+6) :=
    (Routine.seq_runs 27 one two).mono le_rfl (by
      have h : u.size ≤ s.size+3 := one.output_size
      change max (s.size+3) (u.size+3) ≤ _
      omega)
  obtain ⟨t,run,out,bank⟩ := embed_runs go
  rw [← out] at e
  have h₁ := e.length (r.kept 12 (by decide) (by decide)) (r.kept 13 (by decide) (by decide))
    (Scan.path_mono rev r.frame) (h:=t.heap) (fun _ _ h => h)
  have h₂ := r.length rfl rfl fwd e.frame
  rw [List.length_reverse] at h₁
  refine ⟨t,u,i,j,k,l,m,n,run,bank,r,e,e.head,?_,?_,?_,rfl⟩
  · have head := e.rows.2.2
    change field (low t).heap n 9 = .ptr k
    rw [field,head];exact r.head
  · have head := e.frame _ _ r.rows.2.2
    change field (low t).heap k 9 = _
    rw [field,head];rfl
  exact (congrArg₂ Nat.add h₁ h₂).trans List.length_append.symm

end DCH.Unified.Merger.TwoPhaseEngine.Access
