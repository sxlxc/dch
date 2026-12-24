module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardShadow
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLane
import Mathlib.Tactic

/-! Reconstruct a recorded site endpoint from its physical lane caches and cut name. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open DisjointCoreCreate Relabel Refine
namespace GuardLift

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

open Stamp
open SplitterFast (fastSplitter)
open CertRefine
variable {a₀ : SiteEnd S V H} {U W : Finset Point} {L : Finset Shortcut} {n : ℕ}
  {old : ProtectedColoring n} {blue red : Option Point} {r₀ : Exchange.Record tab V H}
  {us : List (SiteInput S)} {ws : List (SiteInput U)}

variable {g : Heap} {z' : SiteData} {u' : Loc} {ℓ ℓ' : Line} {e' : BoundRec}
  {w' : Option Loc} {c' : Cut}

theorem lookup_cache (m : v ∈ job.data.lane d) (n : u' ∈ job.data.lane d)
    (eq : v.cache = u'.cache) : v = u' :=
  List.inj_on_of_nodup_map (Retiring.cache_nd job d) m n eq

theorem cut_ends (m : c ∈ job.data.cuts d) (n : c' ∈ job.data.cuts d)
    (eq : c.addr = c'.addr) : c.left = c'.left ∧ c.right = c'.right := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  obtain ⟨x,mx,key,l,r⟩ := job.post.model.cuts _ _ m
  obtain ⟨y,my,key',l',r'⟩ := job.post.model.cuts _ _ n
  have hd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at hd
  have nd := (Cut.addr_sub _).nodup hd.2.1.2.1
  have same := List.inj_on_of_nodup_map nd (Cut.both (CutList.retained_mem.mp mx).1)
    (Cut.both (CutList.retained_mem.mp my).1) (key.symm.trans (eq.trans key'))
  subst y
  exact ⟨l.trans l'.symm,r.trans r'.symm⟩

theorem ray_ends (m : Wing.RayHit job.data d v w rt)
    (n : Wing.RayHit job.data d u' w' rt)
    (a : v.cache = u'.cache) (b : optPtr (w.map Loc.cache) = optPtr (w'.map Loc.cache)) :
    v = u' ∧ w = w' := by
  cases m with
  | edge e =>
    cases n with
    | edge t =>
      exact ⟨lookup_cache e.mem.1 t.mem.1 a,
        congrArg some (lookup_cache e.mem.2 t.mem.2 (Word.ptr.inj b))⟩
    | wall => contradiction
  | cut m =>
    rename_i z
    generalize eq : some z.addr = route at n
    cases n with
    | wall | edge => contradiction
    | cut n =>
      obtain ⟨l,r⟩ := cut_ends m n (Option.some.inj eq)
      exact ⟨l,congrArg some r⟩
  | wall m =>
    cases n with
    | edge => contradiction
    | wall n =>
      exact ⟨lookup_cache (m.elim List.mem_of_mem_head? List.mem_of_mem_getLast?)
        (n.elim List.mem_of_mem_head? List.mem_of_mem_getLast?) a,rfl⟩

theorem equal_line (a : ℓ.addr = ℓ'.addr) (b : ℓ.a = ℓ'.a) (c : ℓ.b = ℓ'.b)
    (s : ℓ.hitA = ℓ'.hitA) (t : ℓ.hitB = ℓ'.hitB) (u : ℓ.route = ℓ'.route) :
    ℓ = ℓ' := by cases ℓ;cases ℓ';congr

theorem end_equal (m : EndAt job.data d e) (n : EndAt job.data d e')
    (ad : e.addr = e'.addr) (hdr : boundRow e = boundRow e')
    (rows : ∀ l ∈ e.line, ∀ w ∈ e'.line, l.addr = w.addr → lineRow l = lineRow w) :
    e = e' := by
  have k : e.kind = e'.kind := by
    have eq : e.kind.code = e'.kind.code := Word.scalar.inj (congrFun hdr 0)
    revert eq
    generalize e.kind = a
    generalize e'.kind = b
    cases a <;> cases b <;> norm_num [Kind.code]
  have vertex : e.vertex = e'.vertex :=
    lookup_cache (m.elim (·.1) (·.2.1.1)) (n.elim (·.1) (·.2.1.1)) (Word.ptr.inj (congrFun hdr 1))
  have lines : e.line = e'.line := by
    have ptr : optPtr (e.line.map Line.addr) = optPtr (e'.line.map Line.addr) := congrFun hdr 2
    cases ml : e.line <;> cases mr : e'.line <;> rw [ml,mr] at ptr <;>
      try contradiction
    rename_i l r
    have link : l.addr = r.addr := Word.ptr.inj ptr
    have same := rows l ml r mr link
    have la : l.a.cache = r.a.cache := Word.ptr.inj (congrFun same 0)
    have lb : l.b.cache = r.b.cache := Word.ptr.inj (congrFun same 1)
    apply congrArg some
    rcases m with ⟨_,kind,orig⟩|⟨kind,⟨_,orig⟩,hits⟩
    · obtain ⟨_,_,orig'⟩ := n.resolve_right (fun bad =>
        Kind.noConfusion (kind.symm.trans (k.trans bad.1)))
      obtain ⟨a,b,p,q,t⟩ := orig l ml
      obtain ⟨a',b',p',q',t'⟩ := orig' r mr
      exact equal_line link (lookup_cache a a' la) (lookup_cache b b' lb)
        (p.trans p'.symm) (q.trans q'.symm) (t.trans t'.symm)
    obtain ⟨_,⟨_,orig'⟩,hits'⟩ := n.resolve_left (fun bad =>
      Kind.noConfusion (kind.symm.trans (k.trans bad.2.1)))
    obtain ⟨a,b⟩ := orig _ ml
    obtain ⟨a',b'⟩ := orig' _ mr
    obtain ⟨v,mem,hit⟩ := hits _ ml
    obtain ⟨u,mem',hit'⟩ := hits' _ mr
    have route : l.route = r.route := by
      have eq : optPtr l.route = optPtr r.route := congrFun same 4
      cases el : l.route <;> cases er : r.route <;> simp [el,er,optPtr] at eq ⊢
      assumption
    have src : v.cache = u.cache := by
      have eq : optPtr (l.hitA.map Loc.cache) = optPtr (r.hitA.map Loc.cache) := congrFun same 2
      rw [mem,mem'] at eq
      exact Word.ptr.inj eq
    rw [route] at hit
    obtain ⟨a₀,r₀⟩ := ray_ends hit hit' src (congrFun same 3)
    exact equal_line link (lookup_cache a a' la) (lookup_cache b b' lb)
      (mem.trans ((congrArg some a₀).trans mem'.symm)) r₀ route
  cases e;cases e';congr

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish
