module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanAvailable
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalQueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay GuardWindowBridge Schedule
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s : State} {j : Job S T H} {x : Data} {h base : Heap} {z : SiteData}
  {p q l r w : Word} {tail : List SiteData} {events : List Event}

def alone (s : State) (z : SiteData) (p q l r : Word) : State :=
  ⟨s.reg,s.heap.insert z.addr (siteRow z p q l r)⟩

theorem Resident.alone (live : Resident x sd h s z) (nd : z.ids.Nodup)
    (rd : s.heap.lookup z.addr = some (siteRow z p q l r w)) :
    Resident x sd h (Refine.alone s z p q l r) z := by
  rw [site_parts] at nd
  have off := (List.nodup_cons.mp nd).1
  refine ⟨?_,?_,live.flags,?_,live.visible,live.ends,live.orient⟩
  · intro i row lk
    have ne : i ≠ z.addr := fun eq => off (List.mem_append_right _
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (eq ▸ Finmap.mem_of_lookup_eq_some lk))))
    exact (Finmap.lookup_insert_of_ne _ ne).trans (live.storage _ _ lk)
  · intro a b u v next hd
    rw [Refine.alone,Finmap.lookup_insert] at hd
    have eq := Option.some.inj hd
    have aa : p = a := congrFun eq 0
    have bb : q = b := congrFun eq 1
    have uu : l = u := congrFun eq 7
    have vv : r = v := congrFun eq 8
    subst a b u v
    exact live.header _ _ _ _ _ rd
  intro line m
  have mem : line.addr ∈ descriptors z := by
    rcases m with m|m
    · simp [descriptors,show z.lo.line = some line from m]
    simp [descriptors,show z.hi.line = some line from m]
  exact (Finmap.lookup_insert_of_ne _ (show line.addr ≠ z.addr from fun eq =>
    off (List.mem_append_left _ (eq ▸ mem)))).trans (live.lines _ m)

theorem ProbeReady.alone (live : ProbeReady x sd τ h s j) (nd : j.z.ids.Nodup)
    (rd : s.heap.lookup j.z.addr = some (siteRow j.z p q l r w)) :
    ProbeReady x sd τ h (Refine.alone s j.z p q l r) j := by
  cases live with
  | resident res => exact .resident (res.alone nd rd)
  | stamped res tests =>
    rw [site_parts] at nd
    have off := (List.nodup_cons.mp nd).1
    refine .stamped (transfer_stamp res ?_ ?_ ⟨rfl,rfl⟩) tests
    · intro i m
      exact Finmap.lookup_insert_of_ne _ (show i ≠ j.z.addr from fun eq => off (eq ▸ m))
    intro a b u v next hd
    have eq := Option.some.inj (rd.symm.trans hd)
    have aa : p = a := congrFun eq 0
    have bb : q = b := congrFun eq 1
    have uu : l = u := congrFun eq 7
    have vv : r = v := congrFun eq 8
    subst a b u v
    exact ⟨.nil,Finmap.lookup_insert _⟩

set_option maxHeartbeats 600000 in
theorem detach_frame (reg : Region s.heap base j.z.ids)
    (rd : s.heap.lookup j.z.addr = some (siteRow j.z p q l r (front (tail.map SiteData.addr))))
    (work : Worklist s.heap (j.z::tail)) (head : s.reg (port 0) = .ptr j.z.addr)
    (zero : saved s (arg 9) = .nil) (log : Contact.Log base events)
    (live : ProbeReady x sd τ h s j) (cur : Straddles x sd τ s.heap j)
    (a b : Contact.Bank) :
    let one := alone s j.z p q l r
    ScanFrame base (packScan one a b) [j] [] events ∧ PresentJobs x sd τ h one [j] := by
  intro one
  have addr : j.z.addr ∈ j.z.ids := by simp [site_parts]
  have kept : Region one.heap base j.z.ids := by
    apply reg.update
    · simp [one,alone,keys_insert_eq,
        Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))]
    exact fun i m => Finmap.lookup_insert_of_ne _ fun eq => reg.free _ addr (eq ▸ m)
  have all : Region one.heap base (footprint [j] []) := by simpa [footprint] using kept
  obtain ⟨⟨_,_,_,_,u,v,_,lo,hi⟩,_⟩ := work
  have ne := reg.unique
  rw [site_parts] at ne
  have away := (List.nodup_cons.mp ne).1
  refine ⟨⟨⟨one,a,b,saved one (arg 3),rfl,all.split,all.unique,by simp,?_,head,zero,
    (stack_empty _).symm,?_⟩,by simp,log⟩,?_⟩
  · refine ⟨⟨p,q,l,r,u,v,Finmap.lookup_insert _,?_,?_⟩,?_⟩
    · exact (Finmap.lookup_insert_of_ne _ (show j.z.lo.addr ≠ j.z.addr from
        fun eq => away (by simp [descriptors,eq]))).trans lo
    · exact (Finmap.lookup_insert_of_ne _ (show j.z.hi.addr ≠ j.z.addr from
        fun eq => away (by simp [descriptors,eq]))).trans hi
    exact True.intro
  · exact True.intro
  intro job m
  rw [List.mem_singleton.mp m]
  refine ⟨live.alone reg.unique rd,?_⟩
  simpa [Straddles,field,rd,one,alone,
    Option.getD_some,siteRow] using cur

end DCH.Unified.Merger.TwoPhaseEngine.Refine
