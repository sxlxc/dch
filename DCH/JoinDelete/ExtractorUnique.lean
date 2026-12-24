module

public import DCH.JoinDelete.ExtractorPaper
import Mathlib.Tactic

/-! The symbolic book has a unique slot for each visible point. Thus the
fresh address bijection for the new cache can fix every surviving slot. -/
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

theorem unique {i : ℕ} (ok : PaperReplace.Direct.Symbolic.Rep v I raw)
    (vis : p∈I.visible) (seen : (engine_).read v i=some p) :
    i=raw.locate p := by
  obtain ⟨_,idx,⟨_,_,_,_,issued⟩,same⟩ := ok.members _ v.selected
  change ((v.view _ v.selected).book.slot i).map Prod.fst=some p at seen
  obtain ⟨z,row,point⟩ := Option.map_eq_some_iff.mp seen
  rw [same p vis,←point]
  exact (issued.live i z row).2

theorem physically_read {h dir} (state : stored h dir s I loc) (vis : p∈I.visible) :
    impl.read s (loc.locate p)=some p ∧
    FingerTree.Code.read h (loc.locate p) 8=some (.ptr dir) ∧
    ∃base,FingerTree.Code.read h (loc.locate p) 0=some (.ptr base) ∧
      FingerTree.Code.read h base 0=some (.scalar p.1) ∧ FingerTree.Code.read h base 1=some (.scalar p.2) := by
  obtain ⟨ok,reg,l,r,A,B,es,ready,names⟩ := state
  obtain ⟨e,he,point,addr⟩ := Handle.entry ready vis
  obtain ⟨⟨base,valid⟩,_,directory,_⟩ := ready.refs e he
  obtain ⟨d,c,member,name⟩ := valid.owned
  obtain ⟨eq,_,row,lk,x,y⟩ := valid.rows d c member
  change h.lookup c.base=some row at lk
  refine ⟨(verified.locators _ _ _ ok).2 _ vis,?_⟩
  rw [names p vis,addr]
  refine ⟨directory,base,valid.primary,?_,?_⟩
  · rw [←name];simp [FingerTree.Code.read,lk,x,point,eq]
  · rw [←name];simp [FingerTree.Code.read,lk,y,point,eq]

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
