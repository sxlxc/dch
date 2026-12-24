module

public import DCH.JoinDelete.ExtractorPublished
public import DCH.JoinDelete.ForkChecked
import Mathlib.Tactic

/-! The existing guarded tombstone loop on a live interval. The loop visits all reported points, including the test on every base record, and performs no recursive erasure. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

variable {step : PhysicalStep Cache} {z : TraversalState Cache} {stop : Word}
  {xs ys : List Point} {E : Routine 16 9}

theorem scan_living (m : Mem) (z : TraversalState Cache)
    (order : UpperChain z.store=xs++L++ys) (ok : ∀q∈L,live q=true)
    (span : TombstoneFlush.Span m.heap D live root stop L (m.reg 10))
    (right : m.reg 11=stop) (target : m.reg 12=.ptr root) :
    ∃n ticks,(TombstoneFlush.program E).Runs m n ticks m.size ∧
      ticks+8*L.length≤36*L.length+6 ∧ n.heap=m.heap ∧ n.reg 10=stop ∧ n.reg 12=.ptr root ∧
      ∃v d g,CleanRun step live z L [] z L.reverse v d g := by
  let here := fun (h : Storage) (a : TraversalState Cache) => h=m.heap ∧ a=z
  have raw : TombstoneFlush.Raw E step here D live ForkPath.clock m.size root xs ys stop := by
    intro a b q tail shell st _ _ dead scope_
    obtain ⟨seen,eq⟩ := scope_
    rw [st.2,order,List.append_assoc xs seen] at eq
    have same := List.append_cancel_left (List.append_cancel_right eq)
    have hit : q∈L := by rw [same];simp
    exact False.elim (by simpa [dead] using ok q hit)
  obtain ⟨n,b,out,v,d,g,ticks,run,fee,_,⟨heap,rfl⟩,guard_,root_,trace,_,after,_⟩ :=
    TombstoneFlush.program_runs m z xs ys L stop raw ⟨rfl,rfl⟩ le_rfl order span right target
  have same := List.append_cancel_left (List.append_cancel_right (after.symm.trans order))
  subst out
  exact ⟨n,ticks,run,by simpa using fee,heap,guard_,root_,v,d,g,trace⟩

open Merger.Physical.BridgeCode (Script Atom)
variable {a b : TraversalState Cache}

theorem stow
    (done_ : PublishedAt step D live root pre post pivot a b m)
    (order : UpperChain a.store=pre.map Cell.point++pivot.point::post.map Cell.point)
    (cache : Paired D dir m.heap s I loc) (outside : External m.heap dir I root) :
    ∃ w, (commit.code 0).Runs m w 10 m.size ∧ w.size=m.size ∧ Active D root pre post pivot w.heap b ∧
      Paired D dir w.heap s I loc ∧ External w.heap dir I root ∧
      TombstoneFlush.Span w.heap D live root (ptr (headAddr post)) (newlyVisible a.store b.store) (w.reg 10) ∧
      w.reg 11=ptr (headAddr post) ∧ w.reg 12=.ptr root ∧
      ∀i f,f≠6 → f≠7 → FingerTree.Code.read w.heap i f=FingerTree.Code.read m.heap i f := by
  obtain ⟨xs,th,pts,_,bases⟩ := done_.level
  have order := done_.removed.splice order
  obtain ⟨row,lk,_⟩ := fetch th.forward.1
  let h6 := m.heap.insert root (Function.update row 6 (ptr (headAddr post)))
  let h := h6.insert root (Function.update (Function.update row 6 (ptr (headAddr post))) 7 (.ptr pivot.addr))
  let z : Mem := ⟨(((m.put 10 (m.reg 0)).put 11 (ptr (headAddr post))).put 12 (.ptr root)).reg,h⟩
  have put : commit.exec m=some z := by
    simp [commit,Merger.Physical.BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,done_.root,done_.retired,done_.guard_,lk,z,h,h6,Store.put,Function.update]
  have fr6 : Preserves m.heap h6 6 := .edit lk ..
  have fr : Preserves h6 h 7 := .edit (Finmap.lookup_insert ..) ..
  have th6 : Thread h6 root (pre++xs++post) := ⟨th.forward.copy (fun _ _ => fr6.2 _ 1 (by decide)),th.backward.copy
    (fun _ _ => fr6.2 _ 8 (by decide)),th.unique,fr6.chain (by decide) (by decide) (by decide) th.cells⟩
  have held : Active D root pre post pivot h b :=
    ⟨by simp [FingerTree.Code.read,h],by simp [FingerTree.Code.read,h,Function.update],
      (fr.2 _ 8 (by decide)).trans ((fr6.2 _ 8 (by decide)).trans done_.predecessor),
      (done_.detached.preserve fr6 (by decide) (by decide) (by decide)).preserve fr (by decide) (by decide) (by decide),
      (fr.2 _ 2 (by decide)).trans ((fr6.2 _ 2 (by decide)).trans done_.count),xs,
      ⟨th6.forward.copy (fun _ _ => fr.2 _ 1 (by decide)),th6.backward.copy (fun _ _ => fr.2 _ 8 (by decide)),
        th6.unique,fr.chain (by decide) (by decide) (by decide) th6.cells⟩,by simpa [pts] using order.symm,bases⟩
  have payload (q) (hq : HasPayload m.heap q) : HasPayload h q := by
    refine ⟨(fr.2 _ 0 (by decide)).trans ((fr6.2 _ 0 (by decide)).trans hq.1),?_⟩
    exact (hq.2.edit lk (f:=6) (by decide) (by decide) (ptr (headAddr post))).edit
      (Finmap.lookup_insert ..) (by decide) (by decide) _
  have restored : Paired D dir h s I loc ∧ (∀i∈({root} : Finset ℕ),External h dir I i) := by
    refine republish (xs:=[]) cache (fun _ _ r => r) ?_ (by simp) payload ?_
    · simpa using outside
    · intro i away _ f
      have ne : i≠root := by simpa using away
      simp [FingerTree.Code.read,h,h6,Finmap.lookup_insert_of_ne _ ne]
  exact ⟨z,(commit.sound 0 put).1,congrArg Finset.card (fr6.1.trans fr.1).symm,held,restored.1,
    restored.2 _ (by simp),TombstoneFlush.Span.preserve fr (by decide)
      (TombstoneFlush.Span.preserve fr6 (by decide) done_.span),by simp [z,Store.put,Function.update],by simp [z,Store.put],
      fun i f nr ns => (fr.2 i f ns).trans (fr6.2 i f nr)⟩

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
