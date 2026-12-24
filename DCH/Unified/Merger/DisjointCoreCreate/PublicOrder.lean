module
public import DCH.Unified.Merger.DisjointCoreCreate.Names
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open SymbolicBridge (reportable visibleReportSym)
variable {d : Directory} {I : Inputs} {xs ys out : List Loc} {s : Store R_core 10} {f : Heap}

theorem bases {h : Heap} {b : Bool} {w : Word} (rows : RowsAt d b true h w xs) :
    ∀ v ∈ xs, v.base = baseOf d v.point := by
  induction xs generalizing w with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨_,e,_,_,_,_,tail⟩ := rows
    intro x m
    rcases List.mem_cons.mp m with rfl|n
    · exact e
    exact ih tail _ n

theorem triple {xs : List Loc} (len : xs.length = 3) : ∃ a b c, xs = [a,b,c] := by
  match xs with
  | a::b::c::ds =>
    have : ds = [] := by simpa using len
    exact ⟨_,_,_,by rw [this]⟩
  | [] | [_] | [_,_] => simp at len

def PublicOrder (out : List Loc) (I : Inputs) (u : Point → ℕ) :=
  ∃ a b c d e f : Loc, d.base = none ∧ d ∈ out ∧
    ids out = [a.addr,b.addr,c.addr] ++ I.visible.map u ++ [d.addr,e.addr,f.addr]

theorem public_order (legal : I.Legal) (both : Pair d I f s xs ys) (a : Hull I xs ys out) :
    PublicOrder out I (name I xs ys) := by
  obtain ⟨_,l,r⟩ := both.lanes
  obtain ⟨pre,post,lp,lq,shape⟩ := decompose legal l.points r.points a
  obtain ⟨x,y,z,rfl⟩ := triple lp
  obtain ⟨u,v,w,rfl⟩ := triple lq
  have mem : u ∈ out := by rw [shape];simp
  have base : u.base = baseOf d u.point :=
    (List.mem_append.mp (a.subset mem)).elim (bases l.rows u) (bases r.rows u)
  refine ⟨x,y,z,u,v,w,?_,mem,?_⟩
  · have finite : ∀ p ∈ I.visible.map (locate I xs ys), reportable p.point = true := by
      intro p m
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
      exact (located l.points r.points q mq).finite
    let mid := (I.visible.map (locate I xs ys)).map Loc.point
    have live : mid.filter reportable = mid := by
      apply List.filter_eq_self.mpr
      intro p m
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
      exact finite q mq
    have len : (visibleReportSym (out.map Loc.point)).length = I.visible.length := by
      have eq := congrArg List.length (hull_visible legal)
      rw [decode,List.length_map] at eq
      rw [a.symbolic,eq]
    have absent : reportable u.point ≠ true := by
      intro hit
      rw [shape,visibleReportSym,List.map_append,List.map_append,List.filter_append,
        List.filter_append,live,List.length_append,List.length_append] at len
      have count : mid.length = I.visible.length := by simp [mid]
      have pos : 0 < ([u,v,w].map Loc.point |>.filter reportable).length :=
        List.length_pos_of_mem (a:=u.point) (List.mem_filter.mpr ⟨by simp,hit⟩)
      omega
    rw [base]
    unfold baseOf
    cases e : u.point.tag <;> first | rfl | exact (absent (by rw [reportable,e];rfl)).elim
  rw [shape,ids,List.map_append,List.map_append,List.map_map]
  rfl

theorem public_names (both : Pair d I f s xs ys) :
    ∀ p ∈ I.visible, ∃ v ∈ lane xs ys (Tie.leader I ∅ p),
      v.point = real ∅ (Tie.leader I ∅ p) p ∧ v.addr = name I xs ys p := by
  obtain ⟨_,l,r⟩ := both.lanes
  intro p m
  have win := located l.points r.points p m
  exact ⟨_,win.1,win.2,rfl⟩

end DCH.Unified.Merger.DisjointCoreCreate
