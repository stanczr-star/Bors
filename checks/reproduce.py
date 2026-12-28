"""Numerical checks for the RAR trajectory. No part of the proof uses the solver.

Usage: python3 reproduce.py
Dependencies: numpy, scipy. Add matplotlib to render the full companion plot
with python3 rar_tov_trajectory.py. The typeset figure is the repository PNG.
"""
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
from rar_tov_trajectory import E, run


def events(grid, values):
    f = CubicSpline(grid, values)
    return [brentq(f, grid[i], grid[i+1])
            for i in np.flatnonzero(np.diff(np.signbit(values)))]


def integrate(nodes, tol):
    data = run(0.99, N=nodes, rtol=tol)
    if not data['success'] or abs(data['u'][-1] - 1e-8) > 1e-10:
        raise RuntimeError("The cutoff event was not reached.")
    s, x, y = (data[key] for key in ('s', 'x', 'y'))
    xp, yp = CubicSpline(s, x), CubicSpline(s, y)
    oval = events(s, data['V'] - E)
    turns = events(s, y-x)
    if len(oval) != 2 or len(turns) != 3:
        raise RuntimeError("Unexpected count of sampled crossings.")
    values = np.array([[s0, xp(s0), yp(s0)] for s0 in sorted(oval + turns)])
    print(f"nodes={nodes} rtol={tol:g}")
    print("event                    s              x              y")
    for title, row in zip(['A', 'maximum 1', 'minimum', 'maximum 2', 'B'], values):
        print(f"{title:<12}" + "".join(f"{z:15.10f}" for z in row))
    print(f"terminal x={x[-1]:.10f}  maximum sampled truncated potential/E={max(data['P'])/E:.10f}")
    return values


if __name__ == '__main__':
    first = integrate(160, 2e-10)
    second = integrate(320, 2e-11)
    np.testing.assert_array_equal(np.round(first, 6), np.round(second, 6))
    print(f'Largest change in tabulated coordinates: {np.abs(first-second).max():.3e}')
