module

public import DCH.JoinDelete.ExtractorFees
import Mathlib.Tactic

/-! The costed return condition of a ten-register Replace. The source
and result share a caller heap. Transferred shells leave a reusable cache
behind when the caller takes back the output chain. -/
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

structure Response (algorithm : Bool → Routine 10 9) (D : Physical.Directory) (dir : ℕ) (u t : Local) (s : Cache) (I : Inputs)
    (loc : LocatorTable) (d : Bool) (p : Point) (L : List Point) (ans : CallResult Cache)
    (next : LocatorTable) : Prop where
  native : (algorithm d).Runs u t ans.time (u.size+2*L.length+ans.output.length)
  exact_size : t.size+2=u.size+2*L.length+ans.output.length
  covered : 2*L.length+ans.output.length≤ans.peak
  run : publicOps.replace s d (loc.locate p) L ans
  internal : ∃a, Edited s I loc d p L a next.locate ∧ ans=charged L a
  resident : Paired D dir t.heap ans.state (I.replace d p L) next
  packet : Transfer D t.heap (I.report (I.replace d p L)) (t.reg 0) next
    (fun k => Paired D dir k ans.state (I.replace d p L) next)
  ordered : ans.output=(I.report (I.replace d p L)).map next.locate
  decoded : ans.output.map (publicOps.read ans.state)=(I.report (I.replace d p L)).map some
  kept : ∀q∈I.visible,q∈(I.replace d p L).visible → next.locate q=loc.locate q
  work : ans.time+credit_ ans.state≤credit_ s+billed_*(1+L.length+(I.report (I.replace d p L)).length)
  peak : ans.peak≤billed_*(1+I.left.length+I.right.length+L.length)
  live : publicOps.space ans.state≤billed_*(1+(I.replace d p L).left.length+(I.replace d p L).right.length)

abbrev Reply := Response March.algorithm

theorem count_splice (p : Point) (L xs : List Point) :
    (splice p L xs).length≤xs.length+L.length := by
  induction xs with
  | nil => simp [splice]
  | cons q xs ih => simp only [splice,List.length_cons];split <;> simp only [List.length_append,List.length_cons] <;> omega

theorem report_bound (I : Inputs) (d : Bool) (p : Point) (L : List Point) :
    (I.report (I.replace d p L)).length≤I.left.length+I.right.length+L.length := by
    refine (List.length_filter_le _ _).trans ((SharedHandle.Creation.visible_length _).trans ?_)
    have added := count_splice p L (I.side d)
    cases d <;> simp only [Inputs.replace,Inputs.write,Inputs.side,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem covers {a : CallResult Cache} (ok : layout s I loc)
    (e : Edited s I loc d p L a g) : 2*L.length+a.output.length≤a.peak := by
  have len := report_bound I d p L
  obtain ⟨x,r,π,_,_,_,eq⟩ := e.runs
  rw [e.output,List.length_map]
  conv_rhs => rw [eq]
  simp only [Handle.make,Handle.charge,ok.1];omega

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
