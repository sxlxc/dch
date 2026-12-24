module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.LoadSpec

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Mem Split)

/-- The caller supplies local cursor fences and the partition between
the contiguous retired slice and the persistent heap. Surviving cuts
remain in the persistent heap and are referenced by the guard thread. -/
structure Input (j : Fin 10) (high : Bool) (s c l v m g b : Mem) (retired base : Heap)
    (vs : List Loc) (w : Renew.Window) (cs kept : List Cut) (e : Slab.Hook) (after_ : Word) : Prop where
  initial : Split s.heap retired base
  owned : Inventory retired (cs.flatMap Cut.ids)
  unique : (cs.map Cut.addr).Nodup
  cuts : CutSlice retired e.post e.pre cs
  definitions : Cuts.Definitions retired cs
  entry : cutEntry j base e cs
  rootReg : c.reg 9 = .ptr e.root
  boundary : Boundary c base e cs
  postReg : c.reg 10 = optPtr e.post
  cutNil : c.reg 8 = .nil
  laneHead : l.reg 6 = InitLane.first vs
  laneLast : l.reg 11 = optPtr (laneTail vs)
  laneNil : l.reg 8 = .nil
  next : SavedNext base (laneTail vs) after_
  scratch : ScratchInput high v m g b (trimmed base vs) w vs kept
  laneStop : v.reg 10 = .nil
  simple : (vs.map Loc.point).Nodup
  caches : (vs.map Loc.cache).Nodup
  freshOnLane : (w.result.2.flatMap Cuts.ends).Sublist (vs.map Loc.point)
  root : e.root ∈ base.keys
  pre : Live base e.pre
  post : Live base e.post
  last : Live base (laneTail vs)
  pool : ∃ U, w.InPool U
  marks : Slab.MarksReady (trimmed base vs) (cs.map Cut.addr) vs w.result.2

def prepCost (w : Renew.Window) (cs : List Cut) := scratchCost w + 5*cs.length+51

theorem detachedDefs {b : Heap} {cs : List Cut} (inv : Inventory b (cs.flatMap Cut.ids))
    (defs : Cuts.Definitions b cs) : Cuts.Definitions (detached b cs) cs := by
  have nd := inv.simple
  have off {c : Cut} (m : c ∈ cs) {i : ℕ} (k : i ∈ [c.left.cache,c.right.cache]) :
      i ∉ cs.map Cut.addr := by
    intro hit
    obtain ⟨d,md,eq⟩ := List.mem_map.mp hit
    by_cases h : c = d
    · subst d
      have local_ := (List.nodup_flatMap.mp nd).1 _ m
      exact (List.nodup_cons.mp local_).1 (eq ▸ k)
    have pw : cs.Pairwise (fun a b : Cut =>
      a ≠ b → List.Disjoint a.ids b.ids) := (List.nodup_flatMap.mp nd).2.imp (fun {a b} sep (_ : a ≠ b) => sep)
    let sym : Std.Symm (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
      ⟨fun _ _ sep ne => (sep ne.symm).symm⟩
    exact List.disjoint_left.mp (pw.forall_of_forall (fun _ _ ne => (ne rfl).elim) m md h)
      (List.mem_cons_of_mem _ k) (eq ▸ List.mem_cons_self)
  intro c mc
  have keep (i : ℕ) (m : i ∈ [c.left.cache,c.right.cache]) :
      (detached b cs).lookup i = b.lookup i := by
    unfold detached
    rw [updField_lookup_ne 7 .nil (fun e => off mc m (List.mem_of_mem_head? e)),
        updField_lookup_ne 2 .nil (fun e => off mc m (List.mem_of_getLast? e))]
  exact ⟨(keep _ (by simp)).trans (defs c mc).1,(keep _ (by simp)).trans (defs c mc).2⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
