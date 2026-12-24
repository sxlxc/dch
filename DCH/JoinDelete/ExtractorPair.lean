module

public import DCH.JoinDelete.ExtractorArguments
import Mathlib.Tactic

/-! Two successive physical calls on a common heap. No post-creation
cache hypothesis is required. The creation credit is spent by Replace,
with the same coefficient for directions left and right. -/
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

private theorem combined {a b x y R n m : ℕ}
    (create : a+x≤R*n) (edit : b+y≤x+R*m) : a+b+y≤R*(n+m) := by
  rw [Nat.mul_add];omega

theorem create_replace {xs : List Cell} (initial : I.Legal)
    (left : u.reg 0=head A) (right : u.reg 1=head B) (lhs : Chain u.heap 1 A) (rhs : Chain u.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right)
    (sources : BasesFrom D A B)
    (ch : Chain u.heap 1 xs) (separate : (xs.map Cell.addr).Disjoint (addresses A B))
    (pts : xs.map Cell.point=L) (bases : ∀c∈xs,c.base=D.base c.point)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive after_) :
    ∃t dir l r a loc v ans next,
      Startup.Initialized D u t I dir l r A B a loc ∧
      Response Zig.algorithm D dir (enterCall t (loc.locate p) (head xs)) v a.state I loc d p L ans next ∧
      a.time+ans.time+credit_ ans.state≤billed_*((1+I.left.length+I.right.length)+(1+L.length+(news_).length)) ∧
      max (u.size+2*(A.length+B.length)+3) (t.size+2*L.length+ans.output.length) ≤
        u.size+3*(I.left.length+I.right.length+L.length)+3 := by
  obtain ⟨t,dir,l,r,a,loc,created⟩ := native_create initial left right lhs rhs nd pa pb sources
  obtain ⟨v,ans,next,edit⟩ := created.edit lhs rhs ch separate pts bases legal away dis
  refine ⟨t,dir,l,r,a,loc,v,ans,next,created,edit,combined created.time edit.work,?_⟩
  have count : ans.output.length≤I.left.length+I.right.length+L.length := by
    rw [edit.ordered,List.length_map]
    exact report_bound I d p L
  have size := created.native.output_size
  have al : A.length=I.left.length := by simpa using congrArg List.length pa
  have bl : B.length=I.right.length := by simpa using congrArg List.length pb
  omega

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
