module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FirstEmission
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Phase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open GuardWindowBridge Schedule Dispatch
open scoped Classical

variable {start s u : State} {z : SiteData} {p q l r w : Word}
    {xs tail done : List SiteData} {a b limit rays picks : ℕ}

private theorem local_input (ready : SiteReady s z p q l r w) :
    ∃ u, Popped s u z p q l r w ∧ LocalInput s u z p q l r w (action z) := by
  obtain ⟨_,lo⟩ := ready.lo
  obtain ⟨_,hi⟩ := ready.hi
  obtain ⟨v,go,bank,hp,pos,h,flag,root,code⟩ :=
    popAndClassifyRoutine_runs ready.cur ready.site lo hi
  have pop : Popped s v z p q l r w := ⟨hp,bank,pos,h,flag,root,code,go.output_size⟩
  exact ⟨v,pop,ready.localData v pop⟩

/-- Only actual contacts require clipping fences. Their caches are local to
the active header, even after a split or a previous crossing. -/
theorem Valid.walk_resources (ok : Valid start xs limit rays picks)
    (seen : Reach start xs s ⟨z::tail,done,a,b⟩) {back : Bool} (tag : action z = .walk back)
    (hit : Walk.target s z back ≠ .nil) :
    (∃ i j, i ≠ j ∧ saved start (Emit.source 8) = .ptr i ∧ saved start (Emit.source 9) = .ptr j) ∧
    ∃ v ∈ z.inner, Walk.target s z back = .ptr v.cache := by
  obtain ⟨_,_,p,q,l,r,w,_,data⟩ := ok.live seen
  obtain ⟨u,pop,local_⟩ := local_input data
  have sep : z.addr ≠ z.lo.addr ∧ z.addr ≠ z.hi.addr := by
    obtain ⟨i,lo⟩ := data.lo
    obtain ⟨j,hi⟩ := data.hi
    have off {d : BoundRec} {x} (h : s.heap.lookup d.addr = some (boundRow d x)) : z.addr ≠ d.addr := by
      intro eq
      have head : s.heap.lookup z.addr = some (siteRow z p q l r w) := data.site
      rw [eq,h] at head
      have bad := congrFun (Option.some.inj head) 6
      change Word.nil = Word.scalar _ at bad
      cases bad
    exact ⟨off lo,off hi⟩
  have eq : Walk.target u z back = Walk.target s z back := by
    have ne : (boundary z back).addr ≠ z.addr := by cases back;exact sep.1.symm;exact sep.2.symm
    rw [Walk.target,field,pop.heap,Finmap.lookup_insert_of_ne _ ne]
    rfl
  rw [tag] at local_
  cases local_ with
  | reversed miss => exact (hit (eq.symm.trans miss)).elim
  | @walk _ _ _ x pre rest _ _ _ _ target _ _ _ _ _ _ cut len _ _ c _ _ _ _ _ _ _ _ _ _ _ issue _ =>
    obtain ⟨clip⟩ := issue.clipped
    have left : saved (Crossing.staged (Walk.aimed u z back) c back) (Emit.source 8) = .ptr clip.z.l := clip.left
    have right : saved (Crossing.staged (Walk.aimed u z back) c back) (Emit.source 9) = .ptr clip.z.r := clip.right
    have pair : saved (Walk.aimed u z back) (Emit.source 8) = .ptr clip.z.l ∧
        saved (Walk.aimed u z back) (Emit.source 9) = .ptr clip.z.r := by
      cases back <;> simpa +decide [Crossing.staged,saved,Store.extra,Store.put,slot] using And.intro left right
    rw [Walk.aimed_keep _ _ _ _ (by decide),Walk.aimed_keep _ _ _ _ (by decide),
      pop.bank,ready_fixed _ _ _ (by decide),ready_fixed _ _ _ (by decide),
      seen.fixed _ (by decide) (by decide),seen.fixed _ (by decide) (by decide)] at pair
    refine ⟨⟨_,_,clip.z.diff,pair⟩,?_⟩
    have m : x ∈ z.entries := by rw [cut];cases back <;> simp [traversal]
    have pl : z.entries.map Prod.snd = z.inner.map (fun v => Word.ptr v.cache) :=
      List.map_snd_zip (by simp [len])
    have h := List.mem_map_of_mem (f:=Prod.snd) m
    rw [pl] at h
    obtain ⟨v,mv,key⟩ := List.mem_map.mp h
    exact ⟨v,mv,eq.symm.trans (target.trans key.symm)⟩

theorem Valid.closed_inverted_size (ok : Valid start xs limit rays picks)
    (seen : Reach start xs s ⟨z::tail,done,a,b⟩)
    (e : z.closed = true) (inv : z.lo.kind = .inverted ∨ z.hi.kind = .inverted) : 0 < z.inner.length := by
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := ok.live seen
  obtain ⟨_,_,local_⟩ := local_input data
  rw [(inverted_dispatch inv).1 e] at local_
  cases local_ with
  | reopen h =>
    obtain ⟨i,free⟩ := h.free
    have size := free.real
    simp only [SiteData.entries,List.length_zip,List.length_map] at size
    omega

end DCH.Unified.Merger.DisjointCoreTwoPhase.Phase
