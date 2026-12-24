module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Child
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp

namespace Divide
variable {s t : Splitter.Mem} {z : SiteData} {v n : Loc} {i j k : ℕ} {high : Bool}

theorem Built.rows (a : Built s t high z v n i j k) :
    let d := pending high v n i j
    t.heap.lookup i = some (lineRow (edge high v n i)) ∧
    t.heap.lookup j = some (boundRow d (s.reg (if high then 12 else 13))) ∧
    t.heap.lookup k = some (row high s (child high z d k)) := by
  have ij : i ≠ j := fun e => a.freshBound (Finmap.mem_insert.mpr (.inl e.symm))
  have jk : j ≠ k := fun e => a.freshHeader (Finmap.mem_insert.mpr (.inl e.symm))
  have ik : i ≠ k := fun e => a.freshHeader
    (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inl e.symm))))
  rw [a.heap]
  exact ⟨(Finmap.lookup_insert_of_ne _ ik).trans
    ((Finmap.lookup_insert_of_ne _ ij).trans (Finmap.lookup_insert _)),
    (Finmap.lookup_insert_of_ne _ jk).trans (Finmap.lookup_insert _),Finmap.lookup_insert _⟩

theorem Built.length {stop start} {vs : List TaggedPoint} (a : Built s t high z v n i j k)
    (b : s.reg (if high then 12 else 13) = stop)
    (x : s.reg (if high then 13 else 12) = start)
    (path : Path s.heap high stop start vs) {h : Heap} (inc : Seed.Contains t.heap h) :
    sliceLen h (high,child high z (pending high v n i j) k) = vs.length := by
  obtain ⟨_,bd,head⟩ := a.rows
  rw [b] at bd
  rw [← x] at path
  have out := Scan.path_mono (Scan.path_mono path a.frame) inc
  have sh := inc _ _ head
  have sb := inc _ _ bd
  cases high
  · exact sliceLen_eq (back:=false) (z:=child false z (pending false v n i j) k)
      (p:=s.reg 8) (q:=s.reg 9) (l:=s.reg 12) (r:=s.reg 13) (w:=s.reg 26) sh sb out
  exact sliceLen_eq (back:=true) (z:=child true z (pending true v n i j) k)
    (p:=s.reg 24) (q:=s.reg 25) (l:=s.reg 12) (r:=s.reg 13) (w:=s.reg 26) sh sb out

theorem face_mono {h f : Heap} (face : Shadow.Facing h high v (some n))
    (inc : Seed.Contains h f) : Shadow.Facing f high v (some n) := by
  obtain ⟨c,⟨r,l,p⟩,other⟩ := face
  refine ⟨inc _ _ c,⟨r,inc _ _ l,p⟩,fun w m => ?_⟩
  obtain ⟨d,a,lk,q⟩ := other w m
  exact ⟨inc _ _ d,a,inc _ _ lk,q⟩

def both : Splitter.Code := .seq 27 (make false) (make true)

end Divide

open Divide

def splitChildren := embed both

theorem splitChildren_runs {s : State} {a b : SiteData} {v prev next : Loc}
    {xs ys : List TaggedPoint} (left : Ports (low s) true a) (right : Ports (low s) false b)
    (pivot : (low s).reg 3 = .ptr v.cache)
    (lo : Shadow.Facing s.heap true v (some prev)) (hi : Shadow.Facing s.heap false v (some next))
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
  obtain ⟨u,i,j,k,one,r⟩ := make_runs right pivot lo
  obtain ⟨w,l,m,n,two,e⟩ := make_runs (left.keep r.kept)
    ((r.kept 3 (by decide) (by decide)).trans pivot) (face_mono hi r.frame)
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

end DCH.Unified.Merger.DisjointCoreTwoPhase
