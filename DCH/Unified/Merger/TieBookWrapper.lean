module

public import DCH.Unified.Merger.TieBookWrapper.Replace
public import DCH.Unified.Merger.TieBookWrapper.Reclaim
public import DCH.Unified.Merger.TieBookWrapper.Promotion
import Mathlib.Tactic

/-! Physical stable public locators for a symbolically padded merger.

`padded`, `paddedVisible`, `flipGeometry` and `patchGeometry` justify the core's
finite-point interface. Stable `Tie.Flags` are recovered after retirement.
The intermediate state may also mark the shared pivot.

The wrapper header contains (core root, Book head). Book fields 0 through 4
contain the base, internal locator, previous link, next link and leader bit.
On a shared edit, the internal report is a singleton and the public report
is empty. Otherwise the orders agree. The scan releases internal cells and
allocates distinct Book and caller-owned report rows. Reclamation consumes
the entire Book, the header and the core, leaving the caller's frame intact.
-/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper

/-- Hide the prepared tie state, auxiliary endpoints and internal occurrence
addresses. The only additional resident rows are a header and the visible Book. -/
def physMerger_of_core (M : DisjointPaddedMerger) : DCH.Unified.PhysMerger where
  regs := Width M
  hregs := by have := M.hregs;unfold Width;omega
  create := create M
  replace := replace M
  reclaim := reclaim M
  C := rate M
  hC := by unfold rate;omega
  Rep := Rep M
  valid_loc := Rep.valid
  live_space := Rep.live
  base_disjoint := Rep.base
  locator_base := Rep.locator
  closed_ptrs := Rep.closed
  rep_congr_dir := Rep.congr
  create_runs := by
    intro d I s f a b legal heap ds left right na nb
    obtain ⟨t,i,m,k,w,run,out,fee⟩ := create_runs (M:=M) d I s f a b legal heap ds left right na nb
    obtain ⟨h,o,loc,ids,eq,df,ofr,sep,key,n,rep,_,pkt⟩ := out.rows
    exact ⟨t,h,o,i,loc,k,w,ids,run,eq,df,ofr,sep,key,n,out.top,rep,pkt,fee⟩
  replace_runs := by
    intro d e i I loc k side p L s h f ids rep same edit heap sep ds top ptr pkt nd
    obtain ⟨t,m,k',w,run,out,keep,fee⟩ := replace_runs (s:=s) (rep.congr same) edit
      ⟨heap,sep⟩ ds top ptr pkt nd
    obtain ⟨a,o,loc',ads,eq,df,ofr,dis,key,n,state,addr,report⟩ := out.rows
    exact ⟨t,a,o,loc',k',w,ads,run,eq,df,ofr,dis,key,n,out.top,state,
      by rw [addr];exact keep,report,fee⟩
  reclaim_runs := by
    intro d i I loc k s h f rep heap sep top
    exact reclaim_runs (s:=s) rep ⟨heap,sep⟩ top

end DCH.Unified.Merger.TieBookWrapper
