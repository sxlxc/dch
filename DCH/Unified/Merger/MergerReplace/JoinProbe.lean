module

public import DCH.Unified.Merger.MergerReplace.CloseProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Probe
open SymbolicApply SplitterIO
open Splitter (values)
open FingerTree24SplitJoin (Rep)

def joinQuery := thenQuery physSplitter.join

private theorem retag {es ys : Entries} {color : ProtectedColoring es.length}
    {c : ProtectedColoring ys.length} {w : Word} {p : ℕ} {h : Rows 10}
    (eq : es = ys) (tree : physSplitter.closed w es color p h)
    (red : c.redEnd.val ≤ color.redEnd.val) (blue : color.beforeBlue.val ≤ c.beforeBlue.val) :
    ∃ old, physSplitter.closed w ys old p h ∧ old.Shrinks c := by
  subst ys
  exact ⟨color,tree,red,blue⟩

/-- Join two open trees around an owned middle packet, then probe the
result with both candidate lines. Only the packet length enters the
amortized join cost. The returned heap is the reply's framed heap. -/
theorem joinQuery_runs {base frame a b g : Rows 10} {side : Bool} {ps : List Point}
    {xs mid ys : List Item} {red blue : SymShortcut} {s : Color.State}
    {c : ProtectedColoring (values (xs ++ mid ++ ys)).length} {p q : ℕ}
    (left : Rep (s.reg (Color.port 0)) (s.reg (Color.port 24)) (s.reg (Color.port 25))
      (values xs) p a)
    (right : Rep (s.reg (Color.port 7)) (s.reg (Color.port 8)) (s.reg (Color.port 9))
      (values ys) q b)
    (nx : s.reg (Color.port 26) = .scalar xs.length)
    (ny : s.reg (Color.port 10) = .scalar ys.length)
    (packet : Splitter.Packet frame mid g) (ptr : s.reg (Color.port 31) = firstPtr mid)
    (heap : s.heap = a ∪ b ∪ g) (dis : a.Disjoint b) (sep : (a ∪ b).Disjoint g)
    (sorted : ((values xs ++ values mid ++ values ys).map Prod.fst).Pairwise (· < ·))
    (data : Seed.Payloads base side ps (xs ++ mid ++ ys)) (inc : Seed.Contains base frame)
    (r : Line frame (s.reg (input 0)) red) (l : Line frame (s.reg (input 1)) blue)
    (colors : Colors side ps red blue c)
    (lo : c.redEnd.val ≤ xs.length + mid.length) (hi : xs.length ≤ c.beforeBlue.val) :
    ∃ t z work, joinQuery.Runs s t work (frame.keys.card+physSplitter.C*(1+ps.length)) ∧
      Reply physSplitter.closed physSplitter.scale (values (xs ++ mid ++ ys)) c t frame z ∧
      work+(1+oracleCost)*z ≤ (1+oracleCost)*(physSplitter.scale*(p+q)+
        physSplitter.C*(1+mid.length)+physSplitter.C)+5 := by
  have len (zs : List Item) : (values zs).length = zs.length := List.length_map ..
  obtain ⟨v,u,h,k,run,out,df,closed,fee⟩ := physSplitter.join_runs
    (s.base (R:=32) (K:=MarkRegs)) (values xs) (values ys) mid a b g frame p q left right
    (by rw [len];exact nx) (by rw [len];exact ny) packet ptr heap dis sep sorted
  have eq : values xs ++ values mid ++ values ys = values (xs ++ mid ++ ys) := by
    simp [values]
  have n : (xs ++ mid ++ ys).length = ps.length := List.Forall₂.length_eq data
  have total : 1+(values xs).length+mid.length+(values ys).length = 1+ps.length := by
    rw [len,len,← n,List.length_append,List.length_append]
    omega
  rw [total] at run
  obtain ⟨old,tree,shrinks⟩ := retag (c:=c) eq closed
    (by change _ ≤ (values xs).length+(values mid).length;rw [len xs,len mid];exact lo)
    (by change (values xs).length ≤ _;rw [len xs];exact hi)
  exact thenQuery_runs run out df tree fee data inc shrinks r l colors

end Probe

end DCH.Unified.Merger.MergerReplace
