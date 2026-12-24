module
public import DCH.Unified.Merger.TwoPhaseEngine.RayOrigin
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

variable {win : ColumnRay.Window} {h : Heap} {l r : Word}

theorem Profile.origins (p : Profile x sd τ T G) (pin : PinnedLane x f sd) (clearRows : PinnedLane.Explicit x f sd)
    (wings : Refine.Wings (x.lane sd) win) (inc : Seed.Contains f h)
    (edge : Adjacent (ClippedChain T G) (win.l.eval τ) (win.r.eval τ))
    (start : Starts h win.l win.r l r) :
    Origin x sd true τ win.l win.r l win.left ∧ Origin x sd false τ win.l win.r r win.right := by
  obtain ⟨mid,eq⟩ := wings
  have gap (w : Loc) (m : w ∈ mid) :
      (w.eval τ).1 ∈ Set.Ioo (win.l.eval τ).1 (win.r.eval τ).1 := by
    have ord := upperChain_increasing T
    rw [←p.chain,List.pairwise_map,eq,List.append_assoc] at ord
    obtain ⟨_,rest,low⟩ := List.pairwise_append.mp ord
    exact ⟨low _ (by simp [ColumnRay.Window.left]) _ (List.mem_append_left _ m),
      (List.pairwise_append.mp rest).2.2 _ m _ List.mem_cons_self⟩
  obtain ⟨_,rd,cond⟩ := start
  obtain ⟨_,left,nxt,_⟩ := pin.links win.before win.l (mid ++ win.right)
    (by simpa [ColumnRay.Window.left] using eq)
  obtain ⟨_,right,_,_,prev,free⟩ := pin.links (win.left ++ mid) win.r win.after_ eq
  cases Option.some.inj (rd.symm.trans (inc _ _ left))
  rw [nxt] at cond
  cases mid with
  | nil =>
    rw [ite_eq_left (show first ([] ++ win.right) = .ptr win.r.addr from rfl)] at cond
    refine ⟨⟨win.after_.reverse,win.r,win.before.reverse,?_,?_,.inl ⟨rfl,cond.1⟩⟩,
      ⟨win.before,win.l,win.after_,?_,rfl,.inl ⟨rfl,cond.2⟩⟩⟩ <;>
      simp [ColumnRay.order,eq,ColumnRay.Window.left,ColumnRay.Window.right]
  | cons a rest =>
    have shape : x.lane sd = win.left ++ a :: (rest ++ win.right) := by simpa using eq
    have ma : a ∈ x.lane sd := by simp [shape]
    obtain ⟨_,_,own,_⟩ := p.gap (back:=true) pin edge ma (gap _ List.mem_cons_self)
    have ne : first (a::rest ++ win.right) ≠ .ptr win.r.addr := by
      intro bad
      have addr : a.addr = win.r.addr := Word.ptr.inj bad
      obtain ⟨_,lk,_,_,_,link⟩ := pin.links _ _ _ shape
      have link := clearRows.exact ma lk link
      rw [addr] at lk
      cases Option.some.inj (lk.symm.trans right)
      have clear := (p.clear win.r (by simp [eq,ColumnRay.Window.right])).mp edge.2.1
      have free := free.clear clear
      rw [clear] at free
      rw [own] at link
      exact Word.noConfusion (show Word.ptr _ = .nil from link.symm.trans free)
    rw [ite_eq_right ne] at cond
    obtain ⟨_,lk,rfl,rfl⟩ := cond
    cases Option.some.inj (lk.symm.trans (inc _ _ right))
    rw [prev]
    constructor
    · refine ⟨(rest ++ win.right).reverse,a,win.before.reverse,?_,?_,
        .inr ⟨gap _ List.mem_cons_self,rfl⟩⟩ <;> simp [ColumnRay.order,shape,ColumnRay.Window.left]
    have many : a::rest ≠ [] := List.cons_ne_nil _ _
    generalize whole : a::rest = mid at eq gap many ⊢
    cases mid using List.reverseRecOn with
    | nil => contradiction
    | append_singleton xs w =>
      refine ⟨win.left ++ xs,w,win.after_,?_,rfl,.inr ⟨gap _ (by simp),?_⟩⟩
      · simpa [ColumnRay.order,ColumnRay.Window.right] using eq
      simp [last,DCH.Unified.JoinDelete.optPtr]

end DCH.Unified.Merger.TwoPhaseEngine.Wing
