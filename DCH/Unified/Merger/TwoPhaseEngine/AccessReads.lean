module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessBit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase CertRefine
open TieBookWrapper (Heap Row Split)
open scoped Classical

open Filter PerturbCmp Shadow
variable {f g : Heap} {lane : List Loc} {z : SiteData} {c : ProtectedColoring z.entries.length}

/-- The frame for an ordinary site can be checked before it belongs to an archive. -/
structure Reads (f : Heap) (lane : List Loc) (z : SiteData) : Prop where
  faces : ∀ {v n p}, ShadowNeighbors lane v n p →
    Facing f false v n ∧ Facing f true v p
  lines : ∀ l, l ∈ facingLine z.lo ∨ l ∈ facingLine z.hi → Stored f l

theorem Reads.mono (r : Reads f lane z) (inc : Seed.Contains f g) : Reads g lane z := by
  have liftFace {high v n} (a : Facing f high v n) : Facing g high v n := by
    obtain ⟨cache,⟨row,lk,ptr⟩,adj⟩ := a
    refine ⟨cache.mono inc,⟨row,inc _ _ lk,ptr⟩,fun w m => ?_⟩
    obtain ⟨cw,u,lu,k⟩ := adj w m
    exact ⟨cw.mono inc,u,inc _ _ lu,k⟩
  refine ⟨fun a => ⟨liftFace (r.faces a).1,liftFace (r.faces a).2⟩,fun l m => ?_⟩
  obtain ⟨lk,a,b,x,y⟩ := r.lines l m
  have lift_ {i p} (row : SymbolicCreate.TaggedPointRow f i p) :
      SymbolicCreate.TaggedPointRow g i p := by
    obtain ⟨_,rd,z⟩ := row
    exact ⟨_,inc _ _ rd,z⟩
  exact ⟨inc _ _ lk,a.mono inc,b.mono inc,fun v h => lift_ (x v h),fun v h => lift_ (y v h)⟩

theorem Reads.oracle (r : Reads f lane z) (checks : inspects lane z c) :
    SplitterIO.Oracle shadowOracle coreOracleCost f (lineWord (facingLine z.lo))
      (lineWord (facingLine z.hi)) z.entries c := by
  intro i s a inc left right ptr pay
  obtain ⟨v,n,p,key,adj,bits⟩ := checks i
  rw [key] at pay
  have h := r.mono inc
  obtain ⟨red,blue⟩ := h.faces adj
  obtain ⟨u,go,hu,rb,keep⟩ := Access.runBit_runs 2 ptr pay red left (fun l e => h.lines l (.inl e))
  obtain ⟨t,run,ht,bb,kept⟩ := Access.runBit_runs 3 ((keep 1 (by decide)).trans ptr)
    (v:=v) (high:=true) (n:=p) (by rwa [hu]) (by rwa [hu])
    ((keep 5 (by decide)).trans right) (fun l e => by rw [hu];exact h.lines l (.inr e))
  have sz : u.size = s.size := congrArg (fun g : Rows 10 => g.keys.card) hu
  rw [bits]
  exact ⟨t,(Routine.seq_runs (Color.port 0) go run).mono
    (le_trans (by unfold Shadow.cost;omega) shadow_room) (by omega),
    ht.trans hu,(kept 2 (by decide)).trans rb,bb,fun j d e => (kept j e).trans (keep j d)⟩

end DCH.Unified.Merger.TwoPhaseEngine.Access
